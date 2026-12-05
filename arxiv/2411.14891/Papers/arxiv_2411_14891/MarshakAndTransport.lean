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

public import Papers.arxiv_2411_14891.ClosedFormPDE
public import Papers.arxiv_2411_14891.SimilarityReduction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Marshak Boundary Condition, Self-Similar Flux, and Gray Radiative Transport

Formalizes Section 3.4 (`\label{subsec:Marshak-boundary-condition}`, Eqs. `(44)`–`(50)`) and
Section 4.1 (`\label{subsec:Transport-setup}`, Eqs. `(51)`–`(55)`) of
`manuscript.tex` (`arXiv:2411.14891v1`) under standard Lean axioms:
Marshak boundary bath temperature, self-similar Fick flux and coefficient `B`, gray radiative
transport angular moment balance, `P_1` / blackbody Marshak equivalence, effective scattering
opacity thresholds, and a joint non-vacuity witness.
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Marshak Boundary Condition, Self-Similar Flux, and Bath Temperature -/

/-- The Marshak boundary condition determines the non-negative bath temperature from the surface
temperature and the net surface radiation flux. -/
theorem marshakBC_bathTemp_eq {m : MaterialModel} (hm : m.IsPhysical)
    {E0Val F0Val Finc Ts Tbath : ℝ} (hTbath : 0 ≤ Tbath)
    (hbc : SatisfiesMarshakBCAt m E0Val F0Val Finc Ts Tbath) :
    Tbath = (Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val) ^ ((1 : ℝ) / 4) := by
  rw [satisfiesMarshakBCAt_iff] at hbc; rcases hbc with ⟨h1, h2, h3⟩
  have hpow4 : Tbath ^ (4 : ℕ) = Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val := by
    apply mul_left_cancel₀ hm.a_pos.ne'
    have h4 : m.a * Tbath ^ (4 : ℕ) = m.a * Ts ^ (4 : ℕ) + (2 / m.c) * F0Val := by
      linarith [show (4 / m.c) * Finc = m.a * Tbath ^ (4 : ℕ) by rw [h2]; field_simp [hm.c_pos.ne']]
    rw [h4]; field_simp [hm.a_pos.ne', hm.c_pos.ne']
  rw [← hpow4, ← Real.rpow_natCast Tbath 4, ← Real.rpow_mul hTbath]; norm_num

/-- Converse Marshak boundary condition from surface energy, incoming flux, and bath
temperature formula under non-negative radicand. -/
theorem satisfiesMarshakBCAt_of_bathTemp {m : MaterialModel} (hm : m.IsPhysical)
    {E0Val F0Val Finc Ts Tbath : ℝ} (hE0 : E0Val = m.a * Ts ^ (4 : ℕ))
    (hFinc : Finc = (m.a * m.c / 4) * Tbath ^ (4 : ℕ))
    (hnonneg : 0 ≤ Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val)
    (hTbath : Tbath = (Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val) ^ ((1 : ℝ) / 4)) :
    SatisfiesMarshakBCAt m E0Val F0Val Finc Ts Tbath := by
  rw [satisfiesMarshakBCAt_iff]; refine ⟨?_, hFinc, hE0⟩
  have hpow4 : Tbath ^ (4 : ℕ) = Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val := by
    rw [hTbath, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]; norm_num
  rw [hFinc, hE0, hpow4]; field_simp [hm.a_pos.ne', hm.c_pos.ne']

/-- Equivalence between the Marshak boundary condition and the explicit bath temperature formula
under non-negativity of `Tbath` and the radicand. -/
theorem satisfiesMarshakBCAt_iff_bathTemp {m : MaterialModel} (hm : m.IsPhysical)
    {E0Val F0Val Finc Ts Tbath : ℝ} (hTbath_nonneg : 0 ≤ Tbath)
    (hE0 : E0Val = m.a * Ts ^ (4 : ℕ)) (hFinc : Finc = (m.a * m.c / 4) * Tbath ^ (4 : ℕ))
    (hnonneg : 0 ≤ Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val) :
    SatisfiesMarshakBCAt m E0Val F0Val Finc Ts Tbath ↔
      Tbath = (Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val) ^ ((1 : ℝ) / 4) :=
  ⟨marshakBC_bathTemp_eq hm hTbath_nonneg,
    satisfiesMarshakBCAt_of_bathTemp hm hE0 hFinc hnonneg⟩

/-- Algebraic Fick's law flux evaluation for the self-similar ansatz when the spatial derivative
equals `m.E0 * t ^ (4 * m.tau - m.delta) * (m.simScale m.omega)⁻¹ * f'xi`. -/
theorem fickFlux_radSimAnsatz_eq {m : MaterialModel} (hm : m.IsPhysical)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {g : ℝ → ℝ} {f'xi Ex x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg : 0 < g (m.simCoord m.omega m.delta x t))
    (hEx : Ex = m.E0 * t ^ (4 * m.tau - m.delta) * (m.simScale m.omega)⁻¹ * f'xi) :
    let xi := m.simCoord m.omega m.delta x t;
    -(m.diffusionCoeff (m.tempOfEnergy (m.matSimAnsatz m.tau m.omega m.delta g x t))
        (m.densityProfile m.omega x) * Ex) =
      m.diffCoeffK ^ (1 / (2 - m.omega * (1 + m.lam))) *
        m.E0 ^ (1 + m.alpha / (4 * (2 - m.omega * (1 + m.lam)))) *
        t ^ (4 * m.tau + m.delta - 1) * m.simFlux m.omega (g xi) f'xi xi := by
  intro xi; set d := 2 - m.omega * (1 + m.lam); set w := m.omega * (1 + m.lam)
  have hE0 := MaterialModel.E0_pos hm; have hK := MaterialModel.diffCoeffK_pos hm
  have hS := MaterialModel.simScale_pos hm m.omega
  have hQ : 0 < m.diffCoeffK * m.E0 ^ (m.alpha / 4) := mul_pos hK (Real.rpow_pos_of_pos hE0 _)
  have hxi : 0 < xi := simCoord_pos hm m.omega m.delta hx ht
  have hU : 0 < m.matSimAnsatz m.tau m.omega m.delta g x t := by
    rw [MaterialModel.matSimAnsatz_def]; exact mul_pos (mul_pos hE0 (Real.rpow_pos_of_pos ht _)) hg
  have hxw : x ^ w = xi ^ w * t ^ (m.delta * w) * m.simScale m.omega ^ w := by
    have hx_eq : x = xi * (t ^ m.delta * m.simScale m.omega) := by
      dsimp [xi]; rw [MaterialModel.simCoord_def]
      field_simp [(Real.rpow_pos_of_pos ht _).ne', hS.ne']
    conv_lhs => rw [hx_eq]
    rw [Real.mul_rpow hxi.le (mul_pos (Real.rpow_pos_of_pos ht _) hS).le,
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hS.le, ← Real.rpow_mul ht.le]; ring
  have hUw : (m.matSimAnsatz m.tau m.omega m.delta g x t) ^ (m.alpha / 4) =
      m.E0 ^ (m.alpha / 4) * t ^ (m.alpha * m.tau) * (g xi) ^ (m.alpha / 4) := by
    rw [MaterialModel.matSimAnsatz_def,
      Real.mul_rpow (mul_pos hE0 (Real.rpow_pos_of_pos ht _)).le hg.le,
      Real.mul_rpow hE0.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le,
      show 4 * m.tau * (m.alpha / 4) = m.alpha * m.tau by ring]
  have hSw : (m.diffCoeffK * m.E0 ^ (m.alpha / 4)) * m.simScale m.omega ^ w *
      (m.simScale m.omega)⁻¹ = m.diffCoeffK ^ (1 / d) * m.E0 ^ (m.alpha / (4 * d)) := by
    rw [mul_assoc, ← Real.rpow_neg_one (m.simScale m.omega), ← Real.rpow_add hS,
      ← sub_eq_add_neg, MaterialModel.simScale_def, ← Real.rpow_mul hQ.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (m.diffCoeffK * m.E0 ^ (m.alpha / 4))]
    rw [← Real.rpow_add hQ, show (1 : ℝ) + 1 / d * (w - 1) = 1 / d by
        have hw : w - 1 = 1 - d := by dsimp [d, w]; ring
        rw [hw]; field_simp [hnd]; ring,
      Real.mul_rpow hK.le (Real.rpow_pos_of_pos hE0 _).le, ← Real.rpow_mul hE0.le,
      show m.alpha / 4 * (1 / d) = m.alpha / (4 * d) by ring]
  have ht_tot : t ^ (m.delta * w) * t ^ (m.alpha * m.tau) * t ^ (4 * m.tau - m.delta) =
      t ^ (4 * m.tau + m.delta - 1) := by
    have hdel : m.delta * d = 1 + m.alpha * m.tau := by
      rw [MaterialModel.delta_def, add_comm m.lam 1]; exact div_mul_cancel₀ _ hnd
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1
    have hw : w = 2 - d := by dsimp [d, w]; ring
    linear_combination -hdel + m.delta * hw
  rw [diffusionCoeff_eq_closed hm m.omega hx hU, hEx, hxw, hUw, MaterialModel.simFlux_def,
    show -(m.diffCoeffK * (xi ^ w * t ^ (m.delta * w) * m.simScale m.omega ^ w) *
        (m.E0 ^ (m.alpha / 4) * t ^ (m.alpha * m.tau) * (g xi) ^ (m.alpha / 4)) *
        (m.E0 * t ^ (4 * m.tau - m.delta) * (m.simScale m.omega)⁻¹ * f'xi)) =
      (m.diffCoeffK * m.E0 ^ (m.alpha / 4) * m.simScale m.omega ^ w * (m.simScale m.omega)⁻¹) *
        m.E0 * (t ^ (m.delta * w) * t ^ (m.alpha * m.tau) * t ^ (4 * m.tau - m.delta)) *
        -(xi ^ w * (g xi) ^ (m.alpha / 4) * f'xi) by ring,
    hSw, ht_tot, show m.diffCoeffK ^ (1 / d) * m.E0 ^ (m.alpha / (4 * d)) * m.E0 =
      m.diffCoeffK ^ (1 / d) * (m.E0 ^ (m.alpha / (4 * d)) * m.E0) by ring,
    show m.E0 ^ (m.alpha / (4 * d)) * m.E0 = m.E0 ^ (1 + m.alpha / (4 * d)) by
      rw [Real.rpow_add hE0, Real.rpow_one]; ring]

/-- Self-similar form of Fick's law radiation flux linked directly to
`radSimAnsatz_hasDerivAt_x`. -/
theorem fickFlux_radSimAnsatz {m : MaterialModel} (hm : m.IsPhysical)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {f g : ℝ → ℝ} {f'xi Ex x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg : 0 < g (m.simCoord m.omega m.delta x t))
    (hf : HasDerivAt f f'xi (m.simCoord m.omega m.delta x t))
    (hEx : HasDerivAt (fun z ↦ m.radSimAnsatz m.tau m.omega m.delta f z t) Ex x) :
    let xi := m.simCoord m.omega m.delta x t;
    -(m.diffusionCoeff (m.tempOfEnergy (m.matSimAnsatz m.tau m.omega m.delta g x t))
        (m.densityProfile m.omega x) * Ex) =
      m.diffCoeffK ^ (1 / (2 - m.omega * (1 + m.lam))) *
        m.E0 ^ (1 + m.alpha / (4 * (2 - m.omega * (1 + m.lam)))) *
        t ^ (4 * m.tau + m.delta - 1) * m.simFlux m.omega (g xi) f'xi xi := by
  refine fickFlux_radSimAnsatz_eq hm hnd hx ht hg ?_
  have h1 := hEx.unique (radSimAnsatz_hasDerivAt_x m m.tau m.omega m.delta hf)
  rw [Real.rpow_sub ht]
  linarith [show m.E0 * t ^ (4 * m.tau) / (t ^ m.delta * m.simScale m.omega) * f'xi =
    m.E0 * (t ^ (4 * m.tau) / t ^ m.delta) * (m.simScale m.omega)⁻¹ * f'xi by ring]

/-- Taking the spatial limit `x \to 0^+` of the self-similar Fick flux recovers the boundary
flux governed by the limiting dimensionless origin flux `S0`. -/
theorem fickFlux_tendsto_zero {m : MaterialModel} (hm : m.IsPhysical)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {f' g : ℝ → ℝ} {S0 t : ℝ} (ht : 0 < t)
    (hg_pos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g (m.simCoord m.omega m.delta x t))
    (hS : Filter.Tendsto (fun xi ↦ m.simFlux m.omega (g xi) (f' xi) xi)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds S0)) :
    Filter.Tendsto
      (fun x ↦
        -(m.diffusionCoeff (m.tempOfEnergy (m.matSimAnsatz m.tau m.omega m.delta g x t))
            (m.densityProfile m.omega x) *
          (m.E0 * t ^ (4 * m.tau - m.delta) * (m.simScale m.omega)⁻¹ *
            f' (m.simCoord m.omega m.delta x t))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (m.diffCoeffK ^ (1 / (2 - m.omega * (1 + m.lam))) *
        m.E0 ^ (1 + m.alpha / (4 * (2 - m.omega * (1 + m.lam)))) *
        t ^ (4 * m.tau + m.delta - 1) * S0)) := by
  have hxi : Filter.Tendsto (fun x ↦ m.simCoord m.omega m.delta x t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, by
      filter_upwards [self_mem_nhdsWithin] with x hx; exact simCoord_pos hm _ _ hx ht⟩
    simpa [MaterialModel.simCoord_def] using
      (((continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) 0).div_const
        (t ^ m.delta * m.simScale m.omega)).tendsto).mono_left nhdsWithin_le_nhds
  refine ((hS.comp hxi).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hg_pos] with x hx hgx
  exact (fickFlux_radSimAnsatz_eq hm hnd hx ht hgx rfl).symm

/-- Exact algebraic equivalence between the Marshak surface flux prefactor and `T_0^4 B`. -/
theorem bathCoeffB_eq_marshak_prefactor {m : MaterialModel} (hm : m.IsPhysical) (S0 : ℝ) :
    (2 / (m.a * m.c)) * m.diffCoeffK ^ (1 / (2 - m.omega * (1 + m.lam))) *
        m.E0 ^ (1 + m.alpha / (4 * (2 - m.omega * (1 + m.lam)))) * S0 =
      m.T0 ^ (4 : ℕ) * m.bathCoeffB m.omega S0 := by
  let d := 2 - m.omega * (1 + m.lam); let q := m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam))
  have hE0 := MaterialModel.E0_pos hm; have hT04 : 0 < m.T0 ^ (4 : ℕ) := pow_pos hm.T0_pos 4
  have hq : 0 < q := mul_pos
    (div_pos (mul_pos hm.c_pos hm.G_pos) (by norm_num)) (Real.rpow_pos_of_pos hm.rho0_pos _)
  have hK : m.diffCoeffK ^ (1 / d) = q ^ (1 / d) * m.a ^ (-(m.alpha / (4 * d))) := by
    rw [MaterialModel.diffCoeffK_def]; dsimp [q]
    rw [Real.mul_rpow hq.le (Real.rpow_pos_of_pos hm.a_pos _).le, ← Real.rpow_mul hm.a_pos.le]
    congr 2; ring
  have hE : m.E0 ^ (1 + m.alpha / (4 * d)) =
      (m.a * m.T0 ^ (4 : ℕ)) * m.a ^ (m.alpha / (4 * d)) * (m.T0 ^ m.alpha) ^ (1 / d) := by
    rw [Real.rpow_add hE0, Real.rpow_one, MaterialModel.E0_def, Real.mul_rpow hm.a_pos.le hT04.le,
      ← Real.rpow_natCast m.T0 4, ← Real.rpow_mul hm.T0_pos.le, ← Real.rpow_mul hm.T0_pos.le,
      show ((4 : ℕ) : ℝ) * (m.alpha / (4 * d)) = m.alpha * (1 / d) by push_cast; ring]; ring
  rw [show 2 - m.omega * (1 + m.lam) = d from rfl, hK, hE, MaterialModel.bathCoeffB_def,
    Real.mul_rpow hq.le (Real.rpow_pos_of_pos hm.T0_pos m.alpha).le]
  calc (2 / (m.a * m.c)) * (q ^ (1 / d) * m.a ^ (-(m.alpha / (4 * d)))) *
        (m.a * m.T0 ^ (4 : ℕ) * m.a ^ (m.alpha / (4 * d)) * (m.T0 ^ m.alpha) ^ (1 / d)) * S0
      = ((2 / (m.a * m.c)) * m.a) * m.T0 ^ (4 : ℕ) * (m.a ^ (-(m.alpha / (4 * d))) *
          m.a ^ (m.alpha / (4 * d))) * (q ^ (1 / d) * (m.T0 ^ m.alpha) ^ (1 / d)) * S0 := by ring
    _ = _ := by
        rw [← Real.rpow_add hm.a_pos, neg_add_cancel, Real.rpow_zero, mul_one,
          show (2 / (m.a * m.c)) * m.a = 2 / m.c by field_simp [hm.a_pos.ne']]; ring

/-- Equivalence between the Marshak boundary condition on a self-similar wave and the bath
temperature formula `Tbath = m.bathTemp m.tau m.delta (m.bathCoeffB m.omega S0) t`. -/
theorem selfSimilar_marshakBC_bathTemp {m : MaterialModel} (hm : m.IsPhysical) {S0 t Tbath : ℝ}
    (ht : 0 < t) (hTbath : 0 ≤ Tbath)
    (hnonneg : 0 ≤ 1 + m.bathCoeffB m.omega S0 * t ^ (m.delta - 1)) :
    let E0Val := m.boundaryEnergy m.tau t
    let F0Val := m.diffCoeffK ^ (1 / (2 - m.omega * (1 + m.lam))) *
      m.E0 ^ (1 + m.alpha / (4 * (2 - m.omega * (1 + m.lam)))) *
      t ^ (4 * m.tau + m.delta - 1) * S0
    let Ts := m.surfaceTemp m.tau t
    let Finc := (m.a * m.c / 4) * Tbath ^ (4 : ℕ)
    SatisfiesMarshakBCAt m E0Val F0Val Finc Ts Tbath ↔
      Tbath = m.bathTemp m.tau m.delta (m.bathCoeffB m.omega S0) t := by
  intro E0Val F0Val Ts Finc
  have hTs4 : Ts ^ (4 : ℕ) = m.T0 ^ (4 : ℕ) * t ^ (4 * m.tau) := by
    dsimp [Ts]; rw [MaterialModel.surfaceTemp_def, mul_pow, ← Real.rpow_natCast (t ^ m.tau) 4,
      ← Real.rpow_mul ht.le, show m.tau * ((4 : ℕ) : ℝ) = 4 * m.tau by push_cast; ring]
  have hE0 : E0Val = m.a * Ts ^ (4 : ℕ) := by
    dsimp [E0Val]; rw [MaterialModel.boundaryEnergy_def, MaterialModel.E0_def, hTs4]; ring
  have hrad : Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val =
      (1 + m.bathCoeffB m.omega S0 * t ^ (m.delta - 1)) * m.T0 ^ (4 : ℕ) * t ^ (4 * m.tau) := by
    have hB := bathCoeffB_eq_marshak_prefactor hm S0
    have ht_split : t ^ (4 * m.tau + m.delta - 1) = t ^ (4 * m.tau) * t ^ (m.delta - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    dsimp [F0Val]; rw [hTs4, ht_split]
    linear_combination (t ^ (4 * m.tau) * t ^ (m.delta - 1)) * hB
  have hrad_nonneg : 0 ≤ Ts ^ (4 : ℕ) + (2 / (m.a * m.c)) * F0Val := by
    rw [hrad]; exact mul_nonneg (mul_nonneg hnonneg (pow_nonneg hm.T0_pos.le 4))
      (Real.rpow_nonneg ht.le _)
  rw [satisfiesMarshakBCAt_iff_bathTemp hm hTbath hE0 rfl hrad_nonneg, hrad,
    Real.mul_rpow (mul_nonneg hnonneg (pow_nonneg hm.T0_pos.le 4)) (Real.rpow_nonneg ht.le _),
    Real.mul_rpow hnonneg (pow_nonneg hm.T0_pos.le 4), ← Real.rpow_natCast m.T0 4,
    ← Real.rpow_mul hm.T0_pos.le, ← Real.rpow_mul ht.le, MaterialModel.bathTemp_def,
    show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one,
    show 4 * m.tau * ((1 : ℝ) / 4) = m.tau by ring]

/-- When `\delta = 1`, the Marshak bath temperature reduces to a pure temporal power law with the
same exponent `\tau` as the surface temperature. -/
theorem bathTemp_eq_powerLaw_of_delta_one (m : MaterialModel) (tau B t : ℝ) :
    m.bathTemp tau 1 B t = (1 + B) ^ ((1 : ℝ) / 4) * m.surfaceTemp tau t := by
  rw [MaterialModel.bathTemp_def, sub_self, Real.rpow_zero, mul_one,
    MaterialModel.surfaceTemp_def, mul_assoc]

/-- Ratio of the Marshak bath temperature to the surface temperature for `0 < t`. -/
theorem bathTemp_div_surfaceTemp {m : MaterialModel} (hm : m.IsPhysical) (tau delta B : ℝ)
    {t : ℝ} (ht : 0 < t) :
    m.bathTemp tau delta B t / m.surfaceTemp tau t = (1 + B * t ^ (delta - 1)) ^ ((1 : ℝ) / 4) := by
  rw [MaterialModel.bathTemp_def, MaterialModel.surfaceTemp_def, mul_assoc]
  exact mul_div_cancel_right₀ _ (mul_pos hm.T0_pos (Real.rpow_pos_of_pos ht _)).ne'

/-- When `\delta \ne 1` and `B \ne 0`, the ratio `T_bath(t) / T_s(t)` varies strictly with `t`. -/
theorem bathTemp_ratio_nonconstant_of_delta_ne_one {m : MaterialModel} (hm : m.IsPhysical)
    (tau : ℝ) {delta B t₁ t₂ : ℝ} (hdelta : delta ≠ 1) (hB : B ≠ 0)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hne : t₁ ≠ t₂)
    (h1 : 0 ≤ 1 + B * t₁ ^ (delta - 1)) (h2 : 0 ≤ 1 + B * t₂ ^ (delta - 1)) :
    m.bathTemp tau delta B t₁ / m.surfaceTemp tau t₁ ≠
      m.bathTemp tau delta B t₂ / m.surfaceTemp tau t₂ := by
  rw [bathTemp_div_surfaceTemp hm tau delta B ht₁, bathTemp_div_surfaceTemp hm tau delta B ht₂]
  intro heq; have hpow4 := congrArg (· ^ (4 : ℕ)) heq
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 4, ← Real.rpow_mul h1, ← Real.rpow_mul h2,
    show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hpow4
  exact hne (Real.rpow_left_injOn (sub_ne_zero.mpr hdelta) ht₁.le ht₂.le
    (mul_left_cancel₀ hB (by linarith)))

/-- For `B > 0`, `T_bath(t)` is a pure temporal power law `C t^\tau` on `(0, \infty)` iff
`\delta = 1`. -/
theorem bathTemp_is_powerLaw_tau_iff {m : MaterialModel} (hm : m.IsPhysical) (tau delta : ℝ)
    {B : ℝ} (hB : 0 < B) :
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → m.bathTemp tau delta B t = C * t ^ tau) ↔ delta = 1 := by
  constructor
  · rintro ⟨C, hC⟩; by_contra hdelta
    have hEq (t : ℝ) (ht : 0 < t) : m.bathTemp tau delta B t / m.surfaceTemp tau t = C / m.T0 := by
      rw [hC t ht, MaterialModel.surfaceTemp_def]
      field_simp [(Real.rpow_pos_of_pos ht _).ne', hm.T0_pos.ne']
    exact bathTemp_ratio_nonconstant_of_delta_ne_one hm tau hdelta hB.ne' zero_lt_one (by norm_num)
      (by norm_num) (by positivity) (by positivity)
      ((hEq 1 zero_lt_one).trans (hEq 2 (by norm_num)).symm)
  · rintro rfl
    exact ⟨(1 + B) ^ ((1 : ℝ) / 4) * m.T0, fun t _ ↦ by
      rw [bathTemp_eq_powerLaw_of_delta_one, MaterialModel.surfaceTemp_def, mul_assoc]⟩

/-- Increasing `\mathcal{G}` increases `m.bathCoeffB` (equivalently, increasing the total opacity
decreases `m.bathCoeffB`) at fixed non-negative `S0` when `2 - \omega(1 + \lambda) > 0`. -/
theorem bathCoeffB_mono_G {m₁ m₂ : MaterialModel} (hm₁ : m₁.IsPhysical)
    (hc : m₁.c = m₂.c) (hlam : m₁.lam = m₂.lam) (hrho0 : m₁.rho0 = m₂.rho0)
    (hT0 : m₁.T0 = m₂.T0) (halpha : m₁.alpha = m₂.alpha) (hG : m₁.G ≤ m₂.G)
    {omega S0 : ℝ} (hd : 0 < 2 - omega * (1 + m₁.lam)) (hS0 : 0 ≤ S0) :
    m₁.bathCoeffB omega S0 ≤ m₂.bathCoeffB omega S0 := by
  rw [MaterialModel.bathCoeffB_def, MaterialModel.bathCoeffB_def,
    ← hc, ← hlam, ← hrho0, ← hT0, ← halpha]
  have := hm₁.c_pos; have := hm₁.G_pos; have := hm₁.rho0_pos; have := hm₁.T0_pos
  have h1 : 0 ≤ m₁.c * m₁.G / 3 * m₁.rho0 ^ (-(1 + m₁.lam)) * m₁.T0 ^ m₁.alpha := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h1 (by gcongr) (one_div_nonneg.mpr hd.le))
    (div_nonneg (by norm_num) hm₁.c_pos.le)) hS0

/-! ### 2. Gray Radiative Transport Moments, Parametric Derivative, and P1 Equivalence -/

/-- Parametric differentiation under the angular integral for the transport radiation energy
density `E(x, t) = (2 \pi / c) \int_{-1}^1 I(x, \mu', t)\, d\mu'`. -/
theorem hasDerivAt_radEnergy_of_transport (m : MaterialModel) {I : ℝ → ℝ → ℝ → ℝ}
    {It_fn : ℝ → ℝ → ℝ} {u : Set ℝ} {bound : ℝ → ℝ} {x t : ℝ} (hu : u ∈ nhds t)
    (hI_meas : ∀ᶠ s in nhds t, MeasureTheory.AEStronglyMeasurable (fun mp ↦ I x mp s)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hI_int : IntervalIntegrable (fun mp ↦ I x mp t) MeasureTheory.volume (-1) 1)
    (hIt_meas : MeasureTheory.AEStronglyMeasurable (fun mp ↦ It_fn t mp)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hbound : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ s ∈ u, ‖It_fn s mp‖ ≤ bound mp)
    (hbound_int : IntervalIntegrable bound MeasureTheory.volume (-1) 1)
    (hdiff : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ s ∈ u, HasDerivAt (fun r ↦ I x mp r) (It_fn s mp) s) :
    IntervalIntegrable (It_fn t) MeasureTheory.volume (-1) 1 ∧
      HasDerivAt (fun s ↦ (2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, I x mp s)
        ((2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, It_fn t mp) t :=
  let h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hu hI_meas hI_int hIt_meas hbound hbound_int hdiff
  ⟨h.1, h.2.const_mul (2 * Real.pi / m.c)⟩

/-- Parametric differentiation under the angular integral for the transport radiative flux
`F(x, t) = 2 \pi \int_{-1}^1 \mu' I(x, \mu', t)\, d\mu'`. -/
theorem hasDerivAt_radFlux_of_transport {I : ℝ → ℝ → ℝ → ℝ} {Ix_fn : ℝ → ℝ → ℝ}
    {u : Set ℝ} {bound : ℝ → ℝ} {x t : ℝ} (hu : u ∈ nhds x)
    (hI_meas : ∀ᶠ y in nhds x, MeasureTheory.AEStronglyMeasurable (fun mp ↦ mp * I y mp t)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hI_int : IntervalIntegrable (fun mp ↦ mp * I x mp t) MeasureTheory.volume (-1) 1)
    (hIx_meas : MeasureTheory.AEStronglyMeasurable (fun mp ↦ mp * Ix_fn x mp)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hbound : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ y ∈ u, ‖Ix_fn y mp‖ ≤ bound mp)
    (hbound_int : IntervalIntegrable bound MeasureTheory.volume (-1) 1)
    (hdiff : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ y ∈ u, HasDerivAt (fun z ↦ I z mp t) (Ix_fn y mp) y) :
    IntervalIntegrable (fun mp ↦ mp * Ix_fn x mp) MeasureTheory.volume (-1) 1 ∧
      HasDerivAt (fun y ↦ 2 * Real.pi * ∫ mp in (-1 : ℝ)..1, mp * I y mp t)
        (2 * Real.pi * ∫ mp in (-1 : ℝ)..1, mp * Ix_fn x mp) x := by
  have hbound_mu : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ y ∈ u, ‖mp * Ix_fn y mp‖ ≤ bound mp := by
    filter_upwards [hbound] with mp hmp hmem y hy
    have hmem' : mp ∈ Set.Ioc (-1 : ℝ) 1 := by rwa [Set.uIoc_of_le (by norm_num)] at hmem
    simpa [norm_mul, Real.norm_eq_abs] using (mul_le_mul (abs_le.mpr ⟨hmem'.1.le, hmem'.2⟩)
      (hmp hmem y hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hu hI_meas hI_int
    hIx_meas hbound_mu hbound_int
    (by filter_upwards [hdiff] with mp hmp hmem y hy; exact (hmp hmem y hy).const_mul mp)
  exact ⟨h.1, h.2.const_mul (2 * Real.pi)⟩

/-- Integrating the gray radiative transfer equation over `\mu \in [-1, 1]` eliminates the
elastic scattering opacity and yields the gray diffusion radiation energy balance. -/
theorem grayTransport_zeroth_moment_balance {m : MaterialModel} (hm : m.IsPhysical)
    (omega : ℝ) {I : ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {It Ix : ℝ → ℝ} {ut x t : ℝ}
    (htr : SatisfiesGrayTransportAt m omega I T It Ix ut x t)
    (hIt : IntervalIntegrable It MeasureTheory.volume (-1) 1)
    (hIx : IntervalIntegrable (fun muAng ↦ muAng * Ix muAng) MeasureTheory.volume (-1) 1)
    (hI : IntervalIntegrable (fun muAng ↦ I x muAng t) MeasureTheory.volume (-1) 1) :
    let E_tr := (2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, I x mp t
    let Et_tr := (2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, It mp
    let Fx_tr := 2 * Real.pi * ∫ mp in (-1 : ℝ)..1, mp * Ix mp
    Et_tr + Fx_tr =
      m.c * m.absOpacity (T x t) (m.densityProfile omega x) *
        (m.a * (T x t) ^ (4 : ℕ) - E_tr) := by
  intro E_tr Et_tr Fx_tr
  rw [satisfiesGrayTransportAt_iff] at htr; rcases htr with ⟨htrans, _, _⟩
  set ka := m.absOpacity (T x t) (m.densityProfile omega x)
  set ks := m.scatteringOpacity (T x t) (m.densityProfile omega x)
  set Iint := ∫ mp in (-1 : ℝ)..1, I x mp t
  have hcongr : ∫ muAng in (-1 : ℝ)..1,
      ((1 / m.c) * It muAng + muAng * Ix muAng + (ka + ks) * I x muAng t) =
      ∫ _muAng in (-1 : ℝ)..1,
        ((m.a * m.c / (4 * Real.pi)) * ka * (T x t) ^ (4 : ℕ) + (1 / 2 : ℝ) * ks * Iint) :=
    intervalIntegral.integral_congr fun muAng hmem ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hmem; exact (htrans muAng hmem).2.2
  rw [intervalIntegral.integral_add ((hIt.const_mul (1 / m.c)).add hIx) (hI.const_mul _),
    intervalIntegral.integral_add (hIt.const_mul (1 / m.c)) hIx,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hcongr
  have hbal := congrArg (fun z ↦ 2 * Real.pi * z)
    (show (1 / m.c) * (∫ muAng in (-1 : ℝ)..1, It muAng) +
        (∫ muAng in (-1 : ℝ)..1, muAng * Ix muAng) + ka * Iint =
      (m.a * m.c / (2 * Real.pi)) * ka * (T x t) ^ (4 : ℕ) by linear_combination hcongr)
  dsimp [E_tr, Et_tr, Fx_tr]
  field_simp [hm.c_pos.ne', Real.pi_ne_zero] at hbal ⊢; linarith

/-- Total energy conservation `E_t + F_x + u_t = 0` derived directly from
`SatisfiesGrayTransportAt` by combining the zeroth angular moment with Eq. `(52)`. -/
theorem grayTransport_totalEnergyBalance {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ)
    {I : ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {It Ix : ℝ → ℝ} {ut x t : ℝ}
    (htr : SatisfiesGrayTransportAt m omega I T It Ix ut x t)
    (hIt : IntervalIntegrable It MeasureTheory.volume (-1) 1)
    (hIx : IntervalIntegrable (fun muAng ↦ muAng * Ix muAng) MeasureTheory.volume (-1) 1)
    (hI : IntervalIntegrable (fun muAng ↦ I x muAng t) MeasureTheory.volume (-1) 1) :
    (2 * Real.pi / m.c) * (∫ mp in (-1 : ℝ)..1, It mp) +
      2 * Real.pi * (∫ mp in (-1 : ℝ)..1, mp * Ix mp) + ut = 0 := by
  have hbal := grayTransport_zeroth_moment_balance hm omega htr hIt hIx hI
  have hut := ((satisfiesGrayTransportAt_iff _ _ _ _ _ _ _ _ _).mp htr).2.2
  rw [hbal, hut]
  field_simp [hm.c_pos.ne']
  ring

/-- Full parametric differentiation and moment-balance bridge for gray radiative transfer. -/
theorem grayTransport_diffusion_balance_of_dominated {m : MaterialModel} (hm : m.IsPhysical)
    (omega : ℝ) {I : ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {It_fn Ix_fn : ℝ → ℝ → ℝ}
    {ut x t : ℝ} {utDom uxDom : Set ℝ} {bt bx : ℝ → ℝ}
    (hutDom : utDom ∈ nhds t) (huxDom : uxDom ∈ nhds x)
    (htr : SatisfiesGrayTransportAt m omega I T (It_fn t) (Ix_fn x) ut x t)
    (hIt_meas : ∀ᶠ s in nhds t, MeasureTheory.AEStronglyMeasurable (fun mp ↦ I x mp s)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hI_int : IntervalIntegrable (fun mp ↦ I x mp t) MeasureTheory.volume (-1) 1)
    (hIt0_meas : MeasureTheory.AEStronglyMeasurable (fun mp ↦ It_fn t mp)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hbt : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ s ∈ utDom, ‖It_fn s mp‖ ≤ bt mp)
    (hbt_int : IntervalIntegrable bt MeasureTheory.volume (-1) 1)
    (htdiff : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ s ∈ utDom, HasDerivAt (fun r ↦ I x mp r) (It_fn s mp) s)
    (hIx_meas : ∀ᶠ y in nhds x, MeasureTheory.AEStronglyMeasurable (fun mp ↦ mp * I y mp t)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hIx_int : IntervalIntegrable (fun mp ↦ mp * I x mp t) MeasureTheory.volume (-1) 1)
    (hIx0_meas : MeasureTheory.AEStronglyMeasurable (fun mp ↦ mp * Ix_fn x mp)
      (MeasureTheory.volume.restrict (Set.uIoc (-1 : ℝ) 1)))
    (hbx : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ y ∈ uxDom, ‖Ix_fn y mp‖ ≤ bx mp)
    (hbx_int : IntervalIntegrable bx MeasureTheory.volume (-1) 1)
    (hxdiff : ∀ᵐ mp ∂MeasureTheory.volume,
      mp ∈ Set.uIoc (-1 : ℝ) 1 → ∀ y ∈ uxDom, HasDerivAt (fun z ↦ I z mp t) (Ix_fn y mp) y) :
    let E_tr : ℝ → ℝ → ℝ := fun y s ↦ (2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, I y mp s
    let F_tr : ℝ → ℝ → ℝ := fun y s ↦ 2 * Real.pi * ∫ mp in (-1 : ℝ)..1, mp * I y mp s
    let Et_tr := (2 * Real.pi / m.c) * ∫ mp in (-1 : ℝ)..1, It_fn t mp
    let Fx_tr := 2 * Real.pi * ∫ mp in (-1 : ℝ)..1, mp * Ix_fn x mp
    HasDerivAt (fun s ↦ E_tr x s) Et_tr t ∧ HasDerivAt (fun y ↦ F_tr y t) Fx_tr x ∧
      Et_tr + Fx_tr =
        m.c * m.absOpacity (T x t) (m.densityProfile omega x) *
          (m.a * (T x t) ^ (4 : ℕ) - E_tr x t) ∧
      Et_tr + Fx_tr + ut = 0 :=
  let hEt := hasDerivAt_radEnergy_of_transport m hutDom hIt_meas hI_int hIt0_meas hbt hbt_int htdiff
  let hFx := hasDerivAt_radFlux_of_transport huxDom hIx_meas hIx_int hIx0_meas hbx hbx_int hxdiff
  ⟨hEt.2, hFx.2, grayTransport_zeroth_moment_balance hm omega htr hEt.1 hFx.1 hI_int,
    grayTransport_totalEnergyBalance hm omega htr hEt.1 hFx.1 hI_int⟩

/-- Incoming half-range radiative flux from an isotropic blackbody bath at temperature `Tbath`. -/
theorem blackbody_incoming_flux (m : MaterialModel) (Tbath : ℝ) :
    2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * ((m.a * m.c / (4 * Real.pi)) * Tbath ^ (4 : ℕ)) =
      (m.a * m.c / 4) * Tbath ^ (4 : ℕ) := by
  rw [intervalIntegral.integral_mul_const, integral_id]; field_simp [Real.pi_ne_zero]; ring

/-- First-order spherical harmonic (`P_1`) specific radiation intensity
`I(\mu) = (c / (4 \pi)) (E + (3 / c) \mu F)`. -/
noncomputable def p1Intensity (c E F muAng : ℝ) : ℝ :=
  (c / (4 * Real.pi)) * (E + (3 / c) * muAng * F)

/-- Definitional formula for `p1Intensity`. -/
theorem p1Intensity_def (c E F muAng : ℝ) :
    p1Intensity c E F muAng = (c / (4 * Real.pi)) * (E + (3 / c) * muAng * F) := by rfl

/-- Zeroth angular moment of the `P_1` intensity equals the radiation energy density `E_0`. -/
theorem p1Intensity_zeroth_moment {m : MaterialModel} (hm : m.IsPhysical) (E0Val F0Val : ℝ) :
    (2 * Real.pi / m.c) * ∫ muAng in (-1 : ℝ)..1, p1Intensity m.c E0Val F0Val muAng = E0Val := by
  simp_rw [p1Intensity_def]
  rw [show (fun muAng ↦ (m.c / (4 * Real.pi)) * (E0Val + (3 / m.c) * muAng * F0Val)) =
      fun muAng ↦ (m.c / (4 * Real.pi)) * E0Val +
        ((m.c / (4 * Real.pi)) * ((3 / m.c) * F0Val)) * muAng from funext fun _ ↦ by ring,
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id'.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hm.c_pos.ne']; ring

private lemma p1_mu_integral {m : MaterialModel} (E0Val F0Val a b : ℝ) :
    ∫ muAng in a..b, muAng * p1Intensity m.c E0Val F0Val muAng =
      ((m.c / (4 * Real.pi)) * E0Val) * ((b ^ 2 - a ^ 2) / 2) +
        ((m.c / (4 * Real.pi)) * ((3 / m.c) * F0Val)) * ((b ^ 3 - a ^ 3) / 3) := by
  simp_rw [p1Intensity_def]
  rw [show (fun muAng ↦ muAng * ((m.c / (4 * Real.pi)) * (E0Val + (3 / m.c) * muAng * F0Val))) =
      fun muAng ↦ ((m.c / (4 * Real.pi)) * E0Val) * muAng +
        ((m.c / (4 * Real.pi)) * ((3 / m.c) * F0Val)) * muAng ^ (2 : ℕ) from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_add ((continuous_id'.intervalIntegrable _ _).const_mul _)
      (((continuous_pow 2).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]; norm_num

/-- First angular moment of the `P_1` intensity equals the radiation flux `F_0`. -/
theorem p1Intensity_first_moment {m : MaterialModel} (hm : m.IsPhysical) (E0Val F0Val : ℝ) :
    2 * Real.pi * ∫ muAng in (-1 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng = F0Val := by
  rw [p1_mu_integral]; field_simp [Real.pi_ne_zero, hm.c_pos.ne']; ring

/-- Incoming half-range radiative flux `\mu \in [0, 1]` of the `P_1` intensity equals
`(c / 4) E_0 + (1 / 2) F_0`. -/
theorem p1Intensity_halfRange_flux {m : MaterialModel} (hm : m.IsPhysical) (E0Val F0Val : ℝ) :
    2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng =
      (m.c / 4) * E0Val + (1 / 2 : ℝ) * F0Val := by
  rw [p1_mu_integral]; field_simp [Real.pi_ne_zero, hm.c_pos.ne']; ring

/-- Complete `P_1` moment and Marshak boundary derivation: verifies the zeroth, first, and
incoming half-range moments of `p1Intensity`, derives `(4 / c) F_inc = E_0 + (2 / c) F_0`, and
shows that equating the `P_1` half-range flux to the blackbody bath flux yields
`SatisfiesMarshakBCAt`. -/
theorem p1_intensity_moments_and_marshak {m : MaterialModel} (hm : m.IsPhysical)
    (E0Val F0Val Ts Tbath : ℝ) :
    ((2 * Real.pi / m.c) * ∫ muAng in (-1 : ℝ)..1, p1Intensity m.c E0Val F0Val muAng = E0Val) ∧
      (2 * Real.pi * ∫ muAng in (-1 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng = F0Val) ∧
      (2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng =
        (m.c / 4) * E0Val + (1 / 2 : ℝ) * F0Val) ∧
      ((4 / m.c) *
          (2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng) =
        E0Val + (2 / m.c) * F0Val) ∧
      (E0Val = m.a * Ts ^ (4 : ℕ) →
        2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng =
          2 * Real.pi *
            ∫ muAng in (0 : ℝ)..1, muAng * ((m.a * m.c / (4 * Real.pi)) * Tbath ^ (4 : ℕ)) →
        SatisfiesMarshakBCAt m E0Val F0Val
          (2 * Real.pi *
            ∫ muAng in (0 : ℝ)..1, muAng * ((m.a * m.c / (4 * Real.pi)) * Tbath ^ (4 : ℕ)))
          Ts Tbath) := by
  have hhalf := p1Intensity_halfRange_flux hm E0Val F0Val
  have hmarsh :
      (4 / m.c) * (2 * Real.pi * ∫ muAng in (0 : ℝ)..1, muAng * p1Intensity m.c E0Val F0Val muAng) =
        E0Val + (2 / m.c) * F0Val := by rw [hhalf]; field_simp [hm.c_pos.ne']; ring
  refine ⟨p1Intensity_zeroth_moment hm E0Val F0Val, p1Intensity_first_moment hm E0Val F0Val,
    hhalf, hmarsh, fun hE0 hmatch ↦ ?_⟩
  rw [satisfiesMarshakBCAt_iff]
  exact ⟨hmatch ▸ hmarsh, blackbody_incoming_flux m Tbath, hE0⟩

/-! ### 3. Effective Scattering Opacity Non-Negativity and Threshold -/

/-- Total opacity decomposes as the sum of absorption and effective scattering opacities. -/
theorem absOpacity_add_scatteringOpacity (m : MaterialModel) (T rho : ℝ) :
    m.absOpacity T rho + m.scatteringOpacity T rho = m.totalOpacity T rho := by
  rw [MaterialModel.scatteringOpacity_def]; ring

/-- Explicit power-law difference formula for the effective elastic scattering opacity. -/
theorem scatteringOpacity_eq_powerDiff (m : MaterialModel) (T rho : ℝ) :
    m.scatteringOpacity T rho =
      (1 / m.G) * T ^ (-m.alpha) * rho ^ (1 + m.lam) -
        (1 / m.G') * T ^ (-m.alpha') * rho ^ (1 + m.lam') := by
  rw [MaterialModel.scatteringOpacity_def, MaterialModel.totalOpacity_def,
    MaterialModel.absOpacity_def]

/-- When total and absorption opacities share the same exponents, non-negativity of the
scattering opacity reduces to `\mathcal{G} \le \mathcal{G}'`. -/
theorem scatteringOpacity_nonneg_of_equal_exponents {m : MaterialModel} (hm : m.IsPhysical)
    (halpha : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hG : m.G ≤ m.G')
    {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    0 ≤ m.scatteringOpacity T rho := by
  rw [scatteringOpacity_eq_powerDiff, halpha, hlam, sub_nonneg]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm.G_pos hG)
    (mul_nonneg (Real.rpow_nonneg hT.le (-m.alpha')) (Real.rpow_nonneg hrho.le (1 + m.lam')))

/-- Necessary and sufficient threshold condition for non-negative effective scattering opacity
`0 \le k_s(T, \rho)` at `T > 0`, `\rho > 0`. -/
theorem scatteringOpacity_nonneg_iff {m : MaterialModel} (hm : m.IsPhysical)
    {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    0 ≤ m.scatteringOpacity T rho ↔
      T ^ (m.alpha - m.alpha') * rho ^ (m.lam' - m.lam) ≤ m.G' / m.G := by
  rw [scatteringOpacity_eq_powerDiff, sub_nonneg,
    ← mul_le_mul_iff_right₀ (mul_pos (mul_pos hm.G'_pos (Real.rpow_pos_of_pos hT _))
      (Real.rpow_pos_of_pos hrho _) : 0 < m.G' * T ^ m.alpha * rho ^ (-(1 + m.lam))),
    show (m.G' * T ^ m.alpha * rho ^ (-(1 + m.lam))) *
        ((1 / m.G') * T ^ (-m.alpha') * rho ^ (1 + m.lam')) =
      (m.G' * (1 / m.G')) * (T ^ m.alpha * T ^ (-m.alpha')) *
        (rho ^ (-(1 + m.lam)) * rho ^ (1 + m.lam')) by ring,
    show (m.G' * T ^ m.alpha * rho ^ (-(1 + m.lam))) *
        ((1 / m.G) * T ^ (-m.alpha) * rho ^ (1 + m.lam)) =
      (m.G' * (1 / m.G)) * (T ^ m.alpha * T ^ (-m.alpha)) *
        (rho ^ (-(1 + m.lam)) * rho ^ (1 + m.lam)) by ring,
    mul_one_div_cancel hm.G'_pos.ne', one_mul, ← Real.rpow_add hT, ← Real.rpow_add hT,
    ← Real.rpow_add hrho, ← Real.rpow_add hrho, add_neg_cancel, neg_add_cancel, Real.rpow_zero,
    Real.rpow_zero, mul_one, mul_one, mul_one_div, ← sub_eq_add_neg,
    show -(1 + m.lam) + (1 + m.lam') = m.lam' - m.lam by ring]

/-- Exact temperature threshold for negative scattering opacity (`k_t < k_a`) when
`\alpha' < \alpha`, `T > 0`, and `\rho > 0`. -/
theorem scatteringOpacity_neg_iff_of_alpha'_lt {m : MaterialModel} (hm : m.IsPhysical)
    (halpha : m.alpha' < m.alpha) {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    m.scatteringOpacity T rho < 0 ↔
      (m.G' / m.G * rho ^ (m.lam - m.lam')) ^ (1 / (m.alpha - m.alpha')) < T := by
  have hneg := not_congr (scatteringOpacity_nonneg_iff hm hT hrho); rw [not_le, not_le] at hneg
  have hda : 0 < m.alpha - m.alpha' := sub_pos.mpr halpha
  have hpos_rho := Real.rpow_pos_of_pos hrho (m.lam - m.lam')
  have hrhs_pos := mul_pos (div_pos hm.G'_pos hm.G_pos) hpos_rho
  refine hneg.trans ((show m.G' / m.G < T ^ (m.alpha - m.alpha') * rho ^ (m.lam' - m.lam) ↔
      m.G' / m.G * rho ^ (m.lam - m.lam') < T ^ (m.alpha - m.alpha') by
    rw [← mul_lt_mul_iff_left₀ hpos_rho, mul_assoc, ← Real.rpow_add hrho,
      show (m.lam' - m.lam) + (m.lam - m.lam') = 0 by ring, Real.rpow_zero, mul_one]).trans
    ⟨fun hlt ↦ by simpa [← Real.rpow_mul hT.le, one_div, mul_inv_cancel₀ hda.ne'] using
        Real.rpow_lt_rpow hrhs_pos.le hlt (one_div_pos.mpr hda),
      fun hlt ↦ by simpa [← Real.rpow_mul hrhs_pos.le, one_div, inv_mul_cancel₀ hda.ne'] using
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hrhs_pos _).le hlt hda⟩)

/-- High-temperature failure of the equivalent gray transport setup when `\alpha' < \alpha`. -/
theorem scatteringOpacity_neg_of_alpha'_lt {m : MaterialModel} (hm : m.IsPhysical)
    (halpha : m.alpha' < m.alpha) {T rho : ℝ} (hrho : 0 < rho)
    (hT : (m.G' / m.G * rho ^ (m.lam - m.lam')) ^ (1 / (m.alpha - m.alpha')) < T) :
    m.scatteringOpacity T rho < 0 :=
  (scatteringOpacity_neg_iff_of_alpha'_lt hm halpha ((Real.rpow_pos_of_pos
    (mul_pos (div_pos hm.G'_pos hm.G_pos) (Real.rpow_pos_of_pos hrho _)) _).trans hT) hrho).mpr hT

/-- Low-temperature failure of the equivalent gray transport setup when `\alpha < \alpha'`. -/
theorem scatteringOpacity_neg_of_alpha_lt {m : MaterialModel} (hm : m.IsPhysical)
    (halpha : m.alpha < m.alpha') {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho)
    (hT_lt : T < (m.G' / m.G * rho ^ (m.lam - m.lam')) ^ (1 / (m.alpha - m.alpha'))) :
    m.scatteringOpacity T rho < 0 := by
  have hneg := not_congr (scatteringOpacity_nonneg_iff hm hT hrho); rw [not_le, not_le] at hneg
  have hda : m.alpha - m.alpha' < 0 := sub_neg.mpr halpha
  have hbase := mul_pos (div_pos hm.G'_pos hm.G_pos) (Real.rpow_pos_of_pos hrho (m.lam - m.lam'))
  have hinv := Real.rpow_lt_rpow hT.le hT_lt (neg_pos.mpr hda)
  rw [← Real.rpow_mul hbase.le, mul_neg, one_div_mul_cancel hda.ne, Real.rpow_neg_one,
    Real.rpow_neg hT.le, inv_lt_inv₀ (Real.rpow_pos_of_pos hT _) hbase] at hinv
  refine hneg.mpr ?_
  simpa [mul_assoc, ← Real.rpow_add hrho, show (m.lam - m.lam') + (m.lam' - m.lam) = 0 by ring]
    using mul_lt_mul_of_pos_right hinv (Real.rpow_pos_of_pos hrho (m.lam' - m.lam))

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on `samplePhysicalModel`: exhibits a non-trivial Marshak boundary
state (`F_0 = 1 > 0`), an equilibrium `SatisfiesGrayTransportAt` state, and
`0 < k_s(1, \rho(1))`. -/
theorem marshakAndTransport_nonvacuity :
    let m := samplePhysicalModel
    let Tbath := (1 + 2 / (m.a * m.c)) ^ ((1 : ℝ) / 4)
    let Finc := (m.a * m.c / 4) * Tbath ^ (4 : ℕ)
    let I : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ m.a * m.c / (4 * Real.pi)
    m.IsPhysical ∧ SatisfiesMarshakBCAt m m.a 1 Finc 1 Tbath ∧
      SatisfiesGrayTransportAt m m.omega I (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 0 1 1 ∧
      0 < m.scatteringOpacity 1 (m.densityProfile m.omega 1) := by
  intro m Tbath Finc I
  have hm : m.IsPhysical := samplePhysicalModel_isPhysical.1
  have hint : ∫ mp in (-1 : ℝ)..1, I 1 mp 1 = 2 * (m.a * m.c / (4 * Real.pi)) := by
    dsimp [I]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨hm, satisfiesMarshakBCAt_of_bathTemp hm (E0Val := m.a) (F0Val := 1) (Finc := Finc)
      (Ts := 1) (Tbath := Tbath) (by ring) rfl
      (by have := hm.a_pos; have := hm.c_pos; positivity) (by simp [Tbath]),
    (satisfiesGrayTransportAt_iff _ _ _ _ _ _ _ _ _).mpr ⟨fun _ _ ↦
      ⟨hasDerivAt_const (1 : ℝ) _, hasDerivAt_const (1 : ℝ) _, by dsimp [I]; rw [hint]; ring⟩,
      hasDerivAt_const (1 : ℝ) _, by rw [hint]; field_simp [Real.pi_ne_zero]; ring⟩, ?_⟩
  rw [scatteringOpacity_eq_powerDiff, MaterialModel.densityProfile_def, Real.one_rpow, mul_one]
  dsimp [m]; rw [samplePhysicalModel_def]; norm_num

end

end Papers.arxiv_2411_14891
