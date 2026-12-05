module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.IonStability.Growth

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linearized Ion Euler–Poisson Residual Lower Bound and Refutation of Theorem `\ref{th:que}`

This module defines the backward-propagated Duhamel residual `ionResidual` (`ℛ_+`) and its
`L²_x H^{-1/2}_y` norm squared `ionResidualNormSq`, proves the repaired `⟨t⟩^{1/2}` residual
lower bound `ion_que_repaired` and the `t = 0` initial-data lower bound `ion_que_at_zero`, refutes
the positive time-independent / initial-norm-only lower bound claimed in Theorem `\ref{th:que}`
via `ionVanishingWavepacket`, and proves non-vacuity of all standing and Sobolev hypotheses.

## Main declarations

* `Papers.«arxiv-2401.17102».ionResidual`, `ionResidual_def`, `ionResidual_apply`,
  `ionResidual_zero_eq`, `ionResidual_eq_propagator_symmVec`,
  `ion_symmVec_eq_propagator_residual`: backward-propagated Duhamel residual `ℛ_+` and its
  propagator recovery identities.
* `Papers.«arxiv-2401.17102».ionResidualNormSq`, `ionResidualNormSq_def`,
  `ionResidualNormSq_nonneg`, `ionResidual_integrable_summable`: `L²_x H^{-1/2}_y` residual norm
  squared and integrability/summability under `η_+^{in}, ω_+^{in} ∈ L²_x H^{-1/2}_y` and
  `ψ_+^{in} ∈ L²_x H^{-2}_y`.
* `Papers.«arxiv-2401.17102».ion_que_repaired_sq`, `ion_que_repaired`, `ion_que_at_zero`:
  repaired residual-based `⟨t⟩^{1/2}` lower bound and `t = 0` initial-data lower bound.
* `Papers.«arxiv-2401.17102».ion_lower_bound_not_timeIndependent`,
  `ion_lower_bound_not_initialNormFunction`, `ionStability_hypotheses_nonvacuous`:
  standard-Lean-axioms refutations of Theorem `\ref{th:que}` and non-vacuity witness for the
  standing hypotheses.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{th:que}`, and Section 3 (`\label{se:3}`)
  (`main.tex:241-249, 595-619`) ↔ `ionResidual`, `ionResidualNormSq`, `ion_que_repaired`,
  `ion_que_at_zero`, `ion_lower_bound_not_timeIndependent`, and
  `ion_lower_bound_not_initialNormFunction`.

## Formalization notes

* Theorem `\ref{th:que}` (`main.tex:241-249, 595-619`) claims
  `‖Q[u_+](t)‖_{L²} + √(T_+/m_+) ‖η_+(t)‖_{L²} ≳ C^{in}_δ(η_+^{in}, ψ_+^{in}, ω_+^{in}) ⟨t⟩^{1/2}`
  for all `t ≥ 0` with a positive time-independent constant depending only on initial Sobolev
  norms (`‖η_+^{in}‖_{L²_x H^{-1/2}_y}`, `‖ψ_+^{in}‖_{H^{-3/2}_x H^{-2}_y}`,
  `‖ω_+^{in}‖_{L²_x H^{-1/2}_y}`). As proved in `ion_lower_bound_not_timeIndependent` and
  `ion_lower_bound_not_initialNormFunction` via `ionVanishingWavepacket`, no such positive
  time-independent or initial-norm-only constant holds globally for `t ≥ 0`: the proof in
  `main.tex:597-618` bounds from below by the time-dependent Duhamel residual `ℛ_+(t)`
  (`ion_que_repaired`), which vanishes at `t₀ > 0`. Moreover, finiteness of `ionResidualNormSq`
  uses `ψ_+^{in} ∈ L²_x H^{-2}_y` rather than `H^{-3/2}_x H^{-2}_y` (`main.tex:242`).
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology Interval

section ResidualLowerBound

/-- Backward-propagated Duhamel residual `ℛ_+(t, k, ξ)` at time `t` for
`IonLinearizedSolution`. -/
def ionResidual (p : IonParams) (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) : ℂ × ℂ :=
  s.symmVec k ξ 0 +
    (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
      ∫ τ in (0 : ℝ)..t, ionPropagator p k ξ 0 τ (ionForcingVec k ξ τ)

/-- Definitional unfolding of `ionResidual`. -/
theorem ionResidual_def (p : IonParams) (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) :
    ionResidual p s k ξ t =
      s.symmVec k ξ 0 +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, ionPropagator p k ξ 0 τ (ionForcingVec k ξ τ) := by rfl

/-- Pointwise evaluation of `ionResidual`. -/
@[simp, grind =]
theorem ionResidual_apply (p : IonParams) (s : IonLinearizedSolution p) (k : ℤ) (ξ t : ℝ) :
    ionResidual p s k ξ t =
      s.symmVec k ξ 0 +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, ionPropagator p k ξ 0 τ (ionForcingVec k ξ τ) := by rfl

/-- At `t = 0`, `ionResidual` reduces to the initial symmetrized vector `s.symmVec k ξ 0`. -/
theorem ionResidual_zero_eq (p : IonParams) (s : IonLinearizedSolution p) (k : ℤ) (ξ : ℝ) :
    ionResidual p s k ξ 0 = s.symmVec k ξ 0 := by
  simp [ionResidual_apply]

/-- Exact backward-propagator identity `ionResidual p s k ξ t = S_L^+(0, t) (s.symmVec k ξ t)`
for `k ≠ 0`. -/
theorem ionResidual_eq_propagator_symmVec (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    ionResidual p s k ξ t = ionPropagator p k ξ 0 t (s.symmVec k ξ t) := by
  have hh_c : Continuous (ionH k ξ) := @ion_continuous_H k hk ξ
  have hm_c : Continuous (ionM p k ξ) := ion_continuous_M p k ξ
  have hp_c : Continuous (ionP p k ξ) := ion_continuous_P p hk ξ
  have hf_c : Continuous (ionForcingVec k ξ) := by
    rw [show ionForcingVec k ξ = fun τ ↦
        (0, -(((2 * (k : ℝ) ^ 2) / (stripAlpha τ k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) from
      funext (ionForcingVec_apply k ξ)]
    refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_).neg
    exact continuous_const.div
      ((continuous_stripAlpha k ξ).rpow continuous_const fun τ ↦
        Or.inl (stripAlpha_pos τ hk ξ).ne')
      fun τ ↦ (Real.rpow_pos_of_pos (stripAlpha_pos τ hk ξ) _).ne'
  have hint : IntervalIntegrable
      (fun τ ↦ symmPropagator (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t τ (ionForcingVec k ξ τ))
      volume 0 t := by
    have hF_c : Continuous (fun τ ↦ ionPropagator p k ξ t τ (ionForcingVec k ξ τ)) := by
      simp_rw [ionPropagator_def]
      exact ((continuous_symmPropagator hh_c hm_c hp_c).comp
        (continuous_const.prodMk continuous_id)).clm_apply hf_c
    simpa only [← ionPropagator_def] using hF_c.intervalIntegrable 0 t
  rw [s.symmVec_duhamel hk ξ t, map_add]
  simp only [ionPropagator_def]
  rw [symmPropagator_comp_apply hh_c hm_c hp_c 0 t 0, symmPropagator_self hh_c hm_c hp_c 0,
    _root_.one_apply_eq_self, symmPropagator_smul_complex (ionH k ξ) (ionM p k ξ) (ionP p k ξ)
      hh_c hm_c hp_c 0 t,
    ← (symmPropagator (ionH k ξ) (ionM p k ξ) (ionP p k ξ) 0 t).intervalIntegral_comp_comm hint,
    ionResidual_apply]
  congr 2
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [symmPropagator_comp_apply hh_c hm_c hp_c 0 t τ, ionPropagator_def]

/-- Forward-propagator recovery `s.symmVec k ξ t = S_L^+(t, 0) (ionResidual p s k ξ t)` for
`k ≠ 0`. -/
theorem ion_symmVec_eq_propagator_residual (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    s.symmVec k ξ t = ionPropagator p k ξ t 0 (ionResidual p s k ξ t) := by
  have hh_c : Continuous (ionH k ξ) := @ion_continuous_H k hk ξ
  have hm_c : Continuous (ionM p k ξ) := ion_continuous_M p k ξ
  have hp_c : Continuous (ionP p k ξ) := ion_continuous_P p hk ξ
  rw [ionResidual_eq_propagator_symmVec p s hk ξ t]; simp only [ionPropagator_def]
  rw [symmPropagator_comp_apply hh_c hm_c hp_c t 0 t, symmPropagator_self hh_c hm_c hp_c t,
    _root_.one_apply_eq_self]

/-- Squared `L²_x H^{-1/2}_y` norm of the backward-propagated Duhamel residual `ionResidual p s`
at time `t`. -/
def ionResidualNormSq (p : IonParams) (s : IonLinearizedSolution p) (t : ℝ) : ℝ :=
  ∑' k : ℤ, ∫ ξ : ℝ,
    if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)

/-- Definitional unfolding of `ionResidualNormSq`. -/
theorem ionResidualNormSq_def (p : IonParams) (s : IonLinearizedSolution p) (t : ℝ) :
    ionResidualNormSq p s t =
      ∑' k : ℤ, ∫ ξ : ℝ,
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t) := by rfl

/-- Nonnegativity of `ionResidualNormSq`. -/
theorem ionResidualNormSq_nonneg (p : IonParams) (s : IonLinearizedSolution p) (t : ℝ) :
    0 ≤ ionResidualNormSq p s t := by
  rw [ionResidualNormSq_def]
  refine tsum_nonneg fun k ↦ integral_nonneg fun ξ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (stripBracket_pos ξ).le) (symmNormSq_nonneg _)

/-- Slice integrability and `ℤ`-summability of `(stripBracket ξ)⁻¹ * symmNormSq (ionResidual ...)`
under `η_+^{in}, ω_+^{in} ∈ L²_x H^{-1/2}_y` and `ψ_+^{in} ∈ L²_x H^{-2}_y`. -/
theorem ionResidual_integrable_summable (p : IonParams) (s : IonLinearizedSolution p)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy)) (t : ℝ) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)) := by
  have hT := p.hT_pos; have hm := p.hm_pos; have hU := ionNormUpperC_pos p
  have hsum := ion_memStripAnisoSobolev_initSum s hη hω
  obtain ⟨hη_int, hη_sum, _⟩ := ion_aniso_eta_data s hη
  obtain ⟨hψ_int, hψ_sum, _⟩ := ion_aniso_psi_data s hψ
  obtain ⟨hf_int, hf_sum, _⟩ := ion_aniso_sum_data s hsum
  set wη : ℝ := 2 * ionNormUpperC p ^ 2 * (p.T_pos / p.m_pos)
  set wψ : ℝ := 2 * ionNormUpperC p ^ 2
  set wf : ℝ := 16 * Real.pi ^ 2 * ionNormUpperC p ^ 2
  let f : ℤ → ℝ → ℝ := fun k ξ ↦
    if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)
  let g₁ : ℤ → ℝ → ℝ := fun k ξ ↦ wη * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
    stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) * ‖s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₂ : ℤ → ℝ → ℝ := fun k ξ ↦ wψ * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
    stripBracket ξ ^ (2 * (-2 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
  let g₃ : ℤ → ℝ → ℝ := fun k ξ ↦ wf * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
    stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
  let g : ℤ → ℝ → ℝ := fun k ξ ↦ g₁ k ξ + g₂ k ξ + g₃ k ξ
  have hf_nn : ∀ k ξ, 0 ≤ f k ξ := fun k ξ ↦ by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 (stripBracket_pos ξ).le) (symmNormSq_nonneg _)
  have hg_int : ∀ k : ℤ, Integrable (g k) volume := fun k ↦
    ((hη_int k).const_mul wη).add ((hψ_int k).const_mul wψ) |>.add ((hf_int k).const_mul wf)
  have hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, g k ξ) := by
    refine ((hη_sum.mul_left wη).add (hψ_sum.mul_left wψ)).add (hf_sum.mul_left wf) |>.congr
      fun k ↦ ?_
    have h1 := (hη_int k).const_mul wη
    have h2 := (hψ_int k).const_mul wψ
    have h12 : Integrable (fun ξ : ℝ ↦ g₁ k ξ + g₂ k ξ) volume := h1.add h2
    dsimp only [g, g₁, g₂, g₃]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 h2, ← integral_add h12 ((hf_int k).const_mul wf)]
  have hpt : ∀ k ξ, f k ξ ≤ g k ξ := fun k ξ ↦ by
    by_cases hk : k = 0
    · subst hk; simp only [f, ite_true, g, g₁, g₂, g₃]
      have hbr : ∀ (x r : ℝ), 0 ≤ stripBracket x ^ r :=
        fun x r ↦ Real.rpow_nonneg (stripBracket_pos x).le r
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
        exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hbr _ _) (hbr _ _)) (sq_nonneg _))
    · simp only [f, hk, ite_false]
      set nη : ℝ := ‖s.fourierLagEta 0 k ξ‖ ^ 2
      set nψ : ℝ := ‖s.fourierLagPsi 0 k ξ‖ ^ 2
      set nf : ℝ := ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2
      have hbr_pos := stripBracket_pos ξ
      have hprop : symmNormSq (ionResidual p s k ξ t) ≤
          ionNormUpperC p * symmNormSq (s.symmVec k ξ t) := by
        rw [ionResidual_eq_propagator_symmVec p s hk ξ t]
        exact (ionPropagator_normSq_bounds p hk ξ 0 t (s.symmVec k ξ t)).2
      have hsym : symmNormSq (s.symmVec k ξ t) ≤
          2 * ionNormUpperC p *
              ((p.T_pos / p.m_pos) * stripBracket ξ ^ (-1 : ℝ) * nη +
                stripBracket ξ ^ (-3 : ℝ) * nψ) +
            16 * Real.pi ^ 2 * ionNormUpperC p * nf := by
        have h0 := ion_symmNormSq_zero_le p s hk ξ
        exact (ion_symmVec_normSq_le p s hk ξ t).trans (by gcongr)
      have hcomb : symmNormSq (ionResidual p s k ξ t) ≤
          wη * (stripBracket ξ ^ (-1 : ℝ) * nη) + wψ * (stripBracket ξ ^ (-3 : ℝ) * nψ) +
            wf * nf := by
        have := hprop.trans (mul_le_mul_of_nonneg_left hsym hU.le)
        dsimp only [wη, wψ, wf] at *; linarith
      have hinv_eq : (stripBracket ξ)⁻¹ = stripBracket ξ ^ (-1 : ℝ) :=
        (Real.rpow_neg_one (stripBracket ξ)).symm
      have hpow2 :
          (stripBracket ξ)⁻¹ * stripBracket ξ ^ (-1 : ℝ) ≤ stripBracket ξ ^ (-1 : ℝ) := by
        rw [hinv_eq, ← Real.rpow_add hbr_pos]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_stripBracket ξ) (by norm_num)
      have hpow4 :
          (stripBracket ξ)⁻¹ * stripBracket ξ ^ (-3 : ℝ) = stripBracket ξ ^ (-4 : ℝ) := by
        rw [hinv_eq, ← Real.rpow_add hbr_pos]; congr 1; norm_num
      calc (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)
          ≤ (stripBracket ξ)⁻¹ * (wη * (stripBracket ξ ^ (-1 : ℝ) * nη) +
              wψ * (stripBracket ξ ^ (-3 : ℝ) * nψ) + wf * nf) :=
            mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hbr_pos.le)
        _ = wη * (((stripBracket ξ)⁻¹ * stripBracket ξ ^ (-1 : ℝ)) * nη) +
              wψ * (((stripBracket ξ)⁻¹ * stripBracket ξ ^ (-3 : ℝ)) * nψ) +
              wf * ((stripBracket ξ)⁻¹ * nf) := by ring
        _ ≤ wη * (stripBracket ξ ^ (-1 : ℝ) * nη) + wψ * (stripBracket ξ ^ (-4 : ℝ) * nψ) +
              wf * (stripBracket ξ ^ (-1 : ℝ) * nf) := by
            have h3' : (stripBracket ξ)⁻¹ * nf = stripBracket ξ ^ (-1 : ℝ) * nf := by rw [hinv_eq]
            rw [hpow4, h3']
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)) (by positivity)) le_rfl) le_rfl
        _ = g k ξ := by
            dsimp only [g, g₁, g₂, g₃, nη, nψ, nf]
            rw [show stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) = 1 by norm_num,
              show stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) = stripBracket ξ ^ (-1 : ℝ) by
                congr 1; norm_num,
              show stripBracket ξ ^ (2 * (-2 : ℝ)) = stripBracket ξ ^ (-4 : ℝ) by
                congr 1; norm_num]
            simp only [one_mul]
  have hf_meas : ∀ k : ℤ, AEStronglyMeasurable (f k) volume := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [f, aestronglyMeasurable_const]
    · simp only [f, hk, ite_false]
      have hprop_c : Continuous (fun ξ : ℝ ↦ ionPropagator p k ξ 0 t) :=
        (contDiff_two_ionPropagator_right p hk t).continuous.comp
          (continuous_const.prodMk continuous_id)
      have hα_c := ion_continuous_stripAlpha_xi t k
      have hα_ne : ∀ ξ : ℝ, stripAlpha t k ξ ≠ 0 := fun ξ ↦ (stripAlpha_pos t hk ξ).ne'
      have hsym_c : Continuous (fun ξ : ℝ ↦ s.symmVec k ξ t) := by
        simp_rw [s.symmVec_apply]
        have hpow : Continuous (fun ξ ↦
            Complex.ofReal (stripAlpha t k ξ ^ (-(1 / 4 : ℝ)))) :=
          Complex.continuous_ofReal.comp (hα_c.rpow_const fun ξ ↦ Or.inl (hα_ne ξ))
        have hpow3 : Continuous (fun ξ ↦
            Complex.ofReal (stripAlpha t k ξ ^ (-(3 / 4 : ℝ)))) :=
          Complex.continuous_ofReal.comp (hα_c.rpow_const fun ξ ↦ Or.inl (hα_ne ξ))
        exact ((continuous_const.mul hpow).mul (s.continuous_fourierLagEta t k)).prodMk
          (hpow3.mul (s.continuous_fourierLagPsi t k))
      have hres_c : Continuous (fun ξ : ℝ ↦ ionResidual p s k ξ t) := by
        simp_rw [ionResidual_eq_propagator_symmVec p s hk _ t]; exact hprop_c.clm_apply hsym_c
      have hbr_c : Continuous (fun ξ : ℝ ↦ stripBracket ξ) := by
        simp only [stripBracket_apply]; exact Real.continuous_sqrt.comp (by fun_prop)
      have hnorm_c : Continuous (fun ξ : ℝ ↦ symmNormSq (ionResidual p s k ξ t)) := by
        simp_rw [symmNormSq_apply]; exact (hres_c.fst.norm.pow 2).add (hres_c.snd.norm.pow 2)
      exact ((hbr_c.inv₀ fun ξ ↦ (stripBracket_pos ξ).ne').mul hnorm_c).aestronglyMeasurable
  have hc := tsum_integral_mono_of_nonneg hf_nn hpt hf_meas hg_int hg_sum; exact ⟨hc.1, hc.2.1⟩

private lemma ionNormLowerC_le_one (p : IonParams) : ionNormLowerC p ≤ 1 := by
  have hlam := ionLambdaUpperC_ge_one p
  have h1 : (ionLambdaUpperC p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsub_pos : 0 < 1 - Real.sqrt 2 / 4 := by linarith
  have h2 : (1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Real.sqrt_nonneg 2])
  have hexp_nn : 0 ≤ ionExponentC p := by
    rw [ionExponentC_def]
    exact mul_nonneg (inv_nonneg.2 hsub_pos.le) (by have := Real.log_nonneg hlam; positivity)
  have h12 : (ionLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) ≤ 1 :=
    (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have h3 : Real.exp (-ionExponentC p) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hexp_nn)
  rw [ionNormLowerC_def]
  exact (mul_le_mul h12 h3 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- Repaired squared residual lower bound for Theorem `\ref{th:que}`:
`(ionQueLowerC p)^2 ⟨t⟩ ‖ℛ_+(t)‖²_{L²_x H^{-1/2}_y} ≤ ‖Q[u_+](t)‖² + (T_+/m_+) ‖η_+(t)‖²`. -/
theorem ion_que_repaired_sq (p : IonParams) (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    ionQueLowerC p ^ 2 * stripBracket t * ionResidualNormSq p s t ≤
      stripVecL2Norm (s.helmholtzQ t) ^ 2 + (p.T_pos / p.m_pos) * ‖s.etaLp t‖ ^ 2 := by
  have hqt := ion_qt_eta_normSq_eq s havg_eta havg_psi havg_omega t
  have hres := ionResidual_integrable_summable p s hη hω hψ t
  have hnl_pos := ionNormLowerC_pos p; have hnl_le := ionNormLowerC_le_one p
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq2_le4 : Real.sqrt 2 ≤ 4 := by linarith
  have hc_le : ionQueLowerC p ^ 2 ≤ ionNormLowerC p / Real.sqrt 2 := by
    rw [ionQueLowerC_def]
    calc (ionNormLowerC p / 2) ^ 2 = ionNormLowerC p * (ionNormLowerC p / 4) := by ring
      _ ≤ ionNormLowerC p * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) hsq2_pos).2
            (by nlinarith)) hnl_pos.le
      _ = ionNormLowerC p / Real.sqrt 2 := by ring
  set c : ℝ := ionNormLowerC p / Real.sqrt 2
  have hpt : ∀ k ξ,
      (c * stripBracket t) *
          (if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t)) ≤
        if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) := by
    intro k ξ; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false]
      have hα := sqrt_stripAlpha_ge hk t ξ
      have hprop := (ionPropagator_normSq_bounds p hk ξ t 0 (ionResidual p s k ξ t)).1
      rw [← ion_symmVec_eq_propagator_residual p s hk ξ t] at hprop
      have hbr_pos := stripBracket_pos ξ
      calc (c * stripBracket t) * ((stripBracket ξ)⁻¹ * symmNormSq (ionResidual p s k ξ t))
          = (stripBracket t / (Real.sqrt 2 * stripBracket ξ)) *
              (ionNormLowerC p * symmNormSq (ionResidual p s k ξ t)) := by
            dsimp only [c]; field_simp [hsq2_pos.ne', hbr_pos.ne']
        _ ≤ Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) :=
            mul_le_mul hα hprop (mul_nonneg hnl_pos.le (symmNormSq_nonneg _)) (Real.sqrt_nonneg _)
  have hle_sum : (c * stripBracket t) * ionResidualNormSq p s t ≤
      stripVecL2Norm (s.helmholtzQ t) ^ 2 + (p.T_pos / p.m_pos) * ‖s.etaLp t‖ ^ 2 := by
    rw [ionResidualNormSq_def, hqt.2.2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hres.2.mul_left _) hqt.2.1
    rw [← integral_const_mul]; exact integral_mono ((hres.1 k).const_mul _) (hqt.1 k) (hpt k)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (stripBracket_pos t).le)
    (ionResidualNormSq_nonneg p s t)).trans hle_sum

/-- Repaired residual lower bound for Theorem `\ref{th:que}` valid for all `t : ℝ`:
`ionQueLowerC p * √⟨t⟩ * ‖ℛ_+(t)‖_{L²_x H^{-1/2}_y} ≤ ‖Q[u_+](t)‖_{L²} +`
`√(T_+/m_+) ‖η_+(t)‖_{L²}`. -/
theorem ion_que_repaired (p : IonParams) (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    ionQueLowerC p * Real.sqrt (stripBracket t) * Real.sqrt (ionResidualNormSq p s t) ≤
      stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖ := by
  have hT := p.hT_pos; have hm := p.hm_pos
  have hprod : 0 ≤ stripVecL2Norm (s.helmholtzQ t) *
      (Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖) :=
    mul_nonneg (stripVecL2Norm_nonneg _) (by positivity)
  have hsq_rhs :
      (ionQueLowerC p * Real.sqrt (stripBracket t) * Real.sqrt (ionResidualNormSq p s t)) ^ 2 ≤
        (stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (stripBracket_pos t).le,
      Real.sq_sqrt (ionResidualNormSq_nonneg p s t)]
    have hre := ion_que_repaired_sq p s havg_eta havg_psi havg_omega hη hω hψ t
    have hsq_tm : (Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖) ^ 2 =
        (p.T_pos / p.m_pos) * ‖s.etaLp t‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (div_pos hT hm).le]
    nlinarith [hre, hsq_tm, hprod]
  exact le_of_sq_le_sq hsq_rhs (add_nonneg (stripVecL2Norm_nonneg _) (by positivity))

/-- Exact `t = 0` initial-data lower bound matching the initial Sobolev norms in Theorem
`\ref{th:que}`: `ionQueLowerC p * (√(T_+/m_+) ‖η_+^{in}‖_{L²_x H^{-1/2}_y} +
‖ψ_+^{in}‖_{H^{-3/2}_x H^{-2}_y}) ≤ ‖Q[u_+](0)‖_{L²} + √(T_+/m_+) ‖η_+(0)‖_{L²}`. -/
theorem ion_que_at_zero (p : IonParams) (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hψ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitDivC s.ux s.uy)) :
    ionQueLowerC p *
        (Real.sqrt (p.T_pos / p.m_pos) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ +
          ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖) ≤
      stripVecL2Norm (s.helmholtzQ 0) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp 0‖ := by
  have hT := p.hT_pos; have hm := p.hm_pos
  have hzero := (s.zero_x_mean_of_div_curl havg_eta havg_psi havg_omega).1
  have hqt := ion_qt_eta_normSq_eq s havg_eta havg_psi havg_omega 0
  obtain ⟨hη_int, hη_sum, hη_tsum⟩ := ion_aniso_eta_data s hη
  obtain ⟨hψ_int, hψ_sum, hψ_tsum⟩ := ion_aniso_psi_data s hψ
  let f : ℤ → ℝ → ℝ := fun k ξ ↦
    (p.T_pos / p.m_pos) * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
        stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
      stripBracket (k : ℝ) ^ (2 * (-(3 / 2 : ℝ))) * stripBracket ξ ^ (2 * (-2 : ℝ)) *
        ‖s.fourierLagPsi 0 k ξ‖ ^ 2
  have hf_int : ∀ k : ℤ, Integrable (f k) volume := fun k ↦
    ((hη_int k).const_mul (p.T_pos / p.m_pos)).add (hψ_int k)
  have hf_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, f k ξ) := by
    refine ((hη_sum.mul_left (p.T_pos / p.m_pos)).add hψ_sum).congr fun k ↦ ?_; dsimp only [f]
    rw [integral_add ((hη_int k).const_mul (p.T_pos / p.m_pos)) (hψ_int k), integral_const_mul]
  have hpt : ∀ k ξ, f k ξ ≤
      if k = 0 then 0 else Real.sqrt (stripAlpha 0 k ξ) * symmNormSq (s.symmVec k ξ 0) := by
    intro k ξ; by_cases hk : k = 0
    · subst hk; have h0 := hzero 0 ξ; dsimp only [f]; rw [h0.1, h0.2.2]; simp
    · simp only [hk, ite_false]; rw [ion_sqrt_stripAlpha_mul_symmNormSq_eq p s hk ξ 0]
      have hη_le :
          (p.T_pos / p.m_pos) * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
              stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) ≤
            (p.T_pos / p.m_pos) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 := by
        rw [show stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) = 1 by norm_num,
          show stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) = (stripBracket ξ)⁻¹ by
            rw [show (2 * (-(1 / 2 : ℝ))) = (-1 : ℝ) by norm_num, Real.rpow_neg_one], one_mul]
        have hinv : (stripBracket ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_stripBracket ξ)
        have hTm : 0 ≤ p.T_pos / p.m_pos := (div_pos hT hm).le
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖s.fourierLagEta 0 k ξ‖]) hTm
      have hα_le : stripAlpha 0 k ξ ≤ stripBracket (k : ℝ) ^ 3 * stripBracket ξ ^ 4 := by
        calc stripAlpha 0 k ξ = (k : ℝ) ^ 2 + ξ ^ 2 := by simp [stripAlpha_apply]
          _ ≤ stripBracket₂ (k : ℝ) ξ ^ 2 := by rw [stripBracket₂_sq]; linarith
          _ ≤ stripBracket (k : ℝ) ^ 2 * stripBracket ξ ^ 2 := stripBracket₂_sq_le_prod _ _
          _ ≤ stripBracket (k : ℝ) ^ 3 * stripBracket ξ ^ 4 := mul_le_mul
                (pow_le_pow_right₀ (one_le_stripBracket _) (by norm_num))
                (pow_le_pow_right₀ (one_le_stripBracket _) (by norm_num))
                (pow_nonneg (stripBracket_pos _).le _) (pow_nonneg (stripBracket_pos _).le _)
      have hw_le : stripBracket (k : ℝ) ^ (2 * (-(3 / 2 : ℝ))) * stripBracket ξ ^ (2 * (-2 : ℝ)) ≤
          (stripAlpha 0 k ξ)⁻¹ := by
        rw [show (2 * (-(3 / 2 : ℝ))) = ((-3 : ℤ) : ℝ) by norm_num,
          show (2 * (-2 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast, Real.rpow_intCast, zpow_neg, zpow_neg, ← mul_inv]
        norm_cast; exact inv_anti₀ (stripAlpha_pos 0 hk ξ) hα_le
      have hψ_le := mul_le_mul_of_nonneg_right hw_le (sq_nonneg ‖s.fourierLagPsi 0 k ξ‖)
      dsimp only [f]; linarith
  have hsum_le :
      (p.T_pos / p.m_pos) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ^ 2 +
          ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ^ 2 ≤
        stripVecL2Norm (s.helmholtzQ 0) ^ 2 + (p.T_pos / p.m_pos) * ‖s.etaLp 0‖ ^ 2 := by
    calc _ = ∑' k : ℤ, ∫ ξ : ℝ, f k ξ := by
          rw [hη_tsum, hψ_tsum, ← tsum_mul_left, ← (hη_sum.mul_left _).tsum_add hψ_sum]
          refine tsum_congr fun k ↦ ?_; dsimp only [f]
          rw [← integral_const_mul, ← integral_add ((hη_int k).const_mul _) (hψ_int k)]
      _ ≤ ∑' k : ℤ, ∫ ξ : ℝ,
            if k = 0 then 0 else Real.sqrt (stripAlpha 0 k ξ) * symmNormSq (s.symmVec k ξ 0) :=
          Summable.tsum_le_tsum (fun k ↦ integral_mono (hf_int k) (hqt.1 k) (hpt k))
            hf_sum hqt.2.1
      _ = _ := hqt.2.2.symm
  have h2c : 2 * ionQueLowerC p ^ 2 ≤ 1 := by
    rw [ionQueLowerC_def]
    have hnl_pos := ionNormLowerC_pos p; have hnl_le := ionNormLowerC_le_one p; nlinarith
  set X : ℝ := Real.sqrt (p.T_pos / p.m_pos) *
    ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖
  set Y : ℝ := ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖
  have hX_sq : X ^ 2 =
      (p.T_pos / p.m_pos) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ^ 2 := by
    dsimp only [X]; rw [mul_pow, Real.sq_sqrt (div_pos hT hm).le]
  have hsq_tm : (Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp 0‖) ^ 2 =
      (p.T_pos / p.m_pos) * ‖s.etaLp 0‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (div_pos hT hm).le]
  have hsq_final : (ionQueLowerC p * (X + Y)) ^ 2 ≤
      (stripVecL2Norm (s.helmholtzQ 0) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp 0‖) ^ 2 := by
    have h2 : (ionQueLowerC p * (X + Y)) ^ 2 ≤ X ^ 2 + Y ^ 2 := by
      calc (ionQueLowerC p * (X + Y)) ^ 2
          = (2 * ionQueLowerC p ^ 2) * ((X + Y) ^ 2 / 2) := by ring
        _ ≤ 1 * (X ^ 2 + Y ^ 2) :=
            mul_le_mul h2c (by linarith [sq_nonneg (X - Y)]) (by positivity) zero_le_one
        _ = X ^ 2 + Y ^ 2 := one_mul _
    have hprod : 0 ≤ stripVecL2Norm (s.helmholtzQ 0) *
        (Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp 0‖) :=
      mul_nonneg (stripVecL2Norm_nonneg _) (by positivity)
    nlinarith [h2, hX_sq, hsum_le, hsq_tm, hprod]
  exact le_of_sq_le_sq hsq_final (add_nonneg (stripVecL2Norm_nonneg _) (by positivity))

end ResidualLowerBound

section RefutationAndNonvacuity

/-- Standard-Lean-axioms counterexample witness against a global-in-time (`0 ≤ t`) lower bound
with a positive time-independent constant for Theorem `\ref{th:que}`: `ionVanishingWavepacket p`
yields a smooth zero-`x`-mean solution `s` whose initial data lie in every `StripAnisoSobolev`
and `StripSobolev` space with strictly positive norms and whose solenoidal velocity
`s.helmholtzP t₀` is nonzero at `t₀ > 0`, yet no `C > 0` bounds
`‖Q[u_+](t)‖_{L²} + √(T_+/m_+) ‖η_+(t)‖_{L²}` from below by `C √⟨t⟩` for all `t ≥ 0`. -/
theorem ion_lower_bound_not_timeIndependent (p : IonParams) :
    ∃ (s : IonLinearizedSolution p) (t₀ : ℝ), 0 < t₀ ∧
      (∀ y, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ r r' : ℝ, MemStripAnisoSobolev r r' (stripInitEtaC s.eta) ∧
        MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ r' : ℝ, MemStripSobolev r' (stripInitEtaC s.eta) ∧
        MemStripSobolev r' (stripInitDivC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ (r r' : ℝ) (hη : MemStripAnisoSobolev r r' (stripInitEtaC s.eta))
          (hψ : MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy))
          (hω : MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      (∀ (r' : ℝ) (hη : MemStripSobolev r' (stripInitEtaC s.eta))
          (hψ : MemStripSobolev r' (stripInitDivC s.ux s.uy))
          (hω : MemStripSobolev r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      s.helmholtzP t₀ ≠ 0 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        C * Real.sqrt (stripBracket t) ≤
          stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖ := by
  obtain ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, hmem_a, hmem_i, hpos_a, hpos_i,
    hq0, hη0, hp0⟩ := ionVanishingWavepacket p
  refine ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, hmem_a, hmem_i, hpos_a, hpos_i, hp0, ?_⟩
  rintro ⟨C, hC, hbd⟩
  have ht := hbd t₀ ht₀.le
  rw [hq0, hη0, stripVecL2Norm_apply] at ht
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, mul_zero] at ht
  have hpos : 0 < C * Real.sqrt (stripBracket t₀) :=
    mul_pos hC (Real.sqrt_pos.2 (stripBracket_pos t₀))
  linarith

/-- Standard-Lean-axioms refutation of Theorem `\ref{th:que}`: no strictly positive function
`C_in` of the initial Sobolev norms `(‖η_+^{in}‖_{L²_x H^{-1/2}_y},`
`‖ψ_+^{in}‖_{H^{-3/2}_x H^{-2}_y}, ‖ω_+^{in}‖_{L²_x H^{-1/2}_y})` yields a global lower bound
`C_in(...) √⟨t⟩ ≤ ‖Q[u_+](t)‖_{L²} + √(T_+/m_+) ‖η_+(t)‖_{L²}` for all `t ≥ 0` and all smooth
zero-`x`-mean solutions. -/
theorem ion_lower_bound_not_initialNormFunction (p : IonParams) (C_in : ℝ → ℝ → ℝ → ℝ)
    (hC_pos : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 < C_in a b c) :
    ¬ (∀ (s : IonLinearizedSolution p),
        (∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0) →
        (∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0) →
        (∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) →
        ∀ (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
          (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
          (hψ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitDivC s.ux s.uy))
          (t : ℝ), 0 ≤ t →
          C_in ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖
              ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖
              ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ *
            Real.sqrt (stripBracket t) ≤
            stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (p.T_pos / p.m_pos) * ‖s.etaLp t‖) := by
  intro hclaim
  obtain ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, hmem_a, _, hpos_a, _,
    hq0, hη0, _⟩ := ionVanishingWavepacket p
  have hη := (hmem_a 0 (-(1 / 2 : ℝ))).1
  have hω := (hmem_a 0 (-(1 / 2 : ℝ))).2.2.1
  have hψ := (hmem_a (-(3 / 2 : ℝ)) (-2 : ℝ)).2.1
  have hpos0 := hpos_a 0 (-(1 / 2 : ℝ)) hη (hmem_a 0 (-(1 / 2 : ℝ))).2.1 hω
    (hmem_a 0 (-(1 / 2 : ℝ))).2.2.2
  have hposψ := (hpos_a (-(3 / 2 : ℝ)) (-2 : ℝ) (hmem_a (-(3 / 2 : ℝ)) (-2 : ℝ)).1 hψ
    (hmem_a (-(3 / 2 : ℝ)) (-2 : ℝ)).2.2.1 (hmem_a (-(3 / 2 : ℝ)) (-2 : ℝ)).2.2.2).2.1
  have hC := hC_pos _ _ _ hpos0.1 hposψ hpos0.2.2.1
  have ht := hclaim s havg_eta havg_psi havg_omega hη hω hψ t₀ ht₀.le
  rw [hq0, hη0, stripVecL2Norm_apply] at ht
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, mul_zero] at ht
  have hpos : 0 < C_in ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖
      ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖
      ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ *
      Real.sqrt (stripBracket t₀) := mul_pos hC (Real.sqrt_pos.2 (stripBracket_pos t₀))
  linarith

/-- Non-vacuity witness for the standing zero-`x`-mean, anisotropic/isotropic Sobolev, and
positive-initial-norm hypotheses of `ion_uqp_pux`, `ion_uqp_puy`, `ion_uqp_qut`, `ion_uqp`,
`ion_que_repaired`, `ion_que_at_zero`, and Theorem `\ref{th:que}`. -/
theorem ionStability_hypotheses_nonvacuous (p : IonParams) :
    ∃ s : IonLinearizedSolution p,
      (∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0) ∧
      (∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta) ∧
      MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy) ∧
      MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy) ∧
      MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta) ∧
      MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy) ∧
      MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy) ∧
      MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitDivC s.ux s.uy) ∧
      (∀ (r r' : ℝ), MemStripAnisoSobolev r r' (stripInitEtaC s.eta) ∧
        MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ (r' : ℝ), MemStripSobolev r' (stripInitEtaC s.eta) ∧
        MemStripSobolev r' (stripInitDivC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ (r r' : ℝ) (hη : MemStripAnisoSobolev r r' (stripInitEtaC s.eta))
          (hψ : MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy))
          (hω : MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) := by
  obtain ⟨s, _, _, havg_eta, havg_psi, havg_omega, hmem_a, hmem_i, hpos_a, _, _⟩ :=
    ionVanishingWavepacket p
  exact ⟨s, havg_eta, havg_psi, havg_omega,
    (hmem_a 1 2).1, (hmem_a 1 2).2.2.1, (hmem_a (-(1 / 2 : ℝ)) 0).2.1,
    (hmem_a 0 (-(1 / 2 : ℝ))).1, (hmem_a 0 (-(1 / 2 : ℝ))).2.2.1, (hmem_a 0 (-2 : ℝ)).2.1,
    (hmem_a (-(3 / 2 : ℝ)) (-2 : ℝ)).2.1, hmem_a, hmem_i, hpos_a⟩

end RefutationAndNonvacuity

end Papers.arxiv_2401_17102

end
