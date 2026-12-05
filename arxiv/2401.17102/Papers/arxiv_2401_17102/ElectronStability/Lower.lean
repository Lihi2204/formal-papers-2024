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

public import Papers.arxiv_2401_17102.ElectronStability.Growth

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Electron Acoustic/Irrotational Lower Bound, Residual Repair, and Refutation

This module formalizes the Duhamel residual `electronResidual`, its frequency-weighted norm
squared `electronResidualNormSq`, the sharp time-dependent lower bound `electron_que_repaired`,
the `t = 0` lower bound `electron_que_at_zero`, the formal disproofs
`electron_lower_bound_not_timeIndependent` and `electron_lower_bound_not_initialNormFunction` of
Theorem `\ref{eeth:que}`, and the non-vacuity witness `electronStability_hypotheses_nonvacuous`
for `ElectronLinearizedSolution`.

## Main declarations

* `Papers.«arxiv-2401.17102».electronResidual`,
  `Papers.«arxiv-2401.17102».electronResidual_eq_propagator_symmVec`,
  `Papers.«arxiv-2401.17102».electron_symmVec_eq_propagator_residual`:
  Duhamel residual `ℛ_-(t, k, ξ)` satisfying `B_-(t) = S_L^-(t, 0) ℛ_-(t)` for `k ≠ 0`.
* `Papers.«arxiv-2401.17102».electronResidualNormSq`,
  `Papers.«arxiv-2401.17102».electronResidual_integrable_summable`:
  frequency-weighted residual norm squared `∑'_{k ≠ 0} ∫ ⟨ξ⟩⁻¹ |ℛ_-(t, k, ξ)|² dξ` and its
  well-definedness for `η_-^{in}, ω_-^{in} ∈ L^2_x H^{-1/2}_y` and `ψ_-^{in} ∈ L^2_x H^{-2}_y`.
* `Papers.«arxiv-2401.17102».electron_que_repaired_sq`,
  `Papers.«arxiv-2401.17102».electron_que_repaired`,
  `Papers.«arxiv-2401.17102».electron_que_at_zero`:
  sharp `⟨t⟩^{1/2}` lower bound in terms of `electronResidualNormSq` and the `t = 0` initial-data
  lower bound.
* `Papers.«arxiv-2401.17102».electron_lower_bound_not_timeIndependent`,
  `Papers.«arxiv-2401.17102».electron_lower_bound_not_initialNormFunction`,
  `Papers.«arxiv-2401.17102».electronStability_hypotheses_nonvacuous`:
  formal refutations of Theorem `\ref{eeth:que}` and non-vacuity of the standing hypotheses.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{eeth:que}` (`main.tex:319-325`), Section 4
  (`main.tex:824`), and the parallel residual proof of Theorem `\ref{th:que}` (`main.tex:595-619`)
  ↔ `electronResidual`, `electron_que_repaired`, `electron_que_at_zero`, and the formal
  refutations of Theorem `\ref{eeth:que}`.

## Formalization notes

* Theorem `\ref{eeth:que}` (`main.tex:319-325, 824`) fails globally for `t ≥ 0` with any positive
  time-independent or initial-norm constant `C^{in}_σ(η_-^{in}, ψ_-^{in}, ω_-^{in}) > 0`, because
  the residual `ℛ_-` depends on `t` and vanishes identically at a positive time `t₀ > 0` on the
  nontrivial solution `electronVanishingWavepacket` (`electron_lower_bound_not_timeIndependent`,
  `electron_lower_bound_not_initialNormFunction`).
* For general `t : ℝ`, `electronResidualNormSq` uses `ψ_-^{in} ∈ L^2_x H^{-2}_y` rather than
  `H^{-3/2}_x H^{-2}_y` so that the `t = 0` contribution `∑_{k ≠ 0} ⟨k⟩^0 ⟨ξ⟩^{-4} |ψ̂_-^{in}|²` is
  summable uniformly in `k ≠ 0` (`electron_que_at_zero` uses `H^{-3/2}_x H^{-2}_y` at `t = 0`).
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology Interval

/-! ### Duhamel Residual and Propagator Factorization -/

section ElectronResidual

/-- Sheared Lagrangian Duhamel residual `ℛ_-(t, k, ξ)` satisfying
`B_-(t) = S_L^-(t, 0) ℛ_-(t)` for `k ≠ 0`. -/
def electronResidual (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) : ℂ × ℂ :=
  s.symmVec k ξ 0 +
    (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
      ∫ τ in (0 : ℝ)..t, electronPropagator p k ξ 0 τ (electronForcingVec k ξ τ)

/-- Definitional unfolding of `electronResidual`. -/
theorem electronResidual_def (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) :
    electronResidual p s k ξ t =
      s.symmVec k ξ 0 +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, electronPropagator p k ξ 0 τ (electronForcingVec k ξ τ) := by
  rfl

/-- Pointwise evaluation of `electronResidual`. -/
@[simp, grind =]
theorem electronResidual_apply (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ t : ℝ) :
    electronResidual p s k ξ t =
      s.symmVec k ξ 0 +
        (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
          ∫ τ in (0 : ℝ)..t, electronPropagator p k ξ 0 τ (electronForcingVec k ξ τ) := by
  rfl

/-- At `t = 0`, `electronResidual` reduces to `s.symmVec k ξ 0`. -/
theorem electronResidual_zero_eq (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (k : ℤ) (ξ : ℝ) :
    electronResidual p s k ξ 0 = s.symmVec k ξ 0 := by
  rw [electronResidual_apply, intervalIntegral.integral_same, smul_zero, add_zero]

private lemma continuous_electronForcingVec {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (electronForcingVec k ξ) := by
  have heq : electronForcingVec k ξ = fun τ ↦
      ((0 : ℂ), -(((2 * (k : ℝ) ^ 2) / (stripAlpha τ k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) :=
    funext (electronForcingVec_apply k ξ)
  rw [heq]
  refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_).neg
  exact continuous_const.div
    ((continuous_stripAlpha k ξ).rpow continuous_const
      (fun τ ↦ Or.inl (stripAlpha_pos τ hk ξ).ne'))
    (fun τ ↦ (Real.rpow_pos_of_pos (stripAlpha_pos τ hk ξ) _).ne')

private lemma continuous_electronPropagator_forcing (p : ElectronParams) {k : ℤ} (hk : k ≠ 0)
    (ξ t₀ : ℝ) :
    Continuous (fun τ ↦ electronPropagator p k ξ t₀ τ (electronForcingVec k ξ τ)) := by
  have hh := electron_continuous_H k (hk := hk) ξ
  have hm := electron_continuous_M p k ξ
  have hp := electron_continuous_P p hk ξ
  have hprop : Continuous (fun τ ↦ electronPropagator p k ξ t₀ τ) := by
    simp_rw [electronPropagator_def]
    exact (continuous_symmPropagator hh hm hp).comp (continuous_const.prodMk continuous_id)
  exact hprop.clm_apply (continuous_electronForcingVec hk ξ)

/-- Backward propagator relation `ℛ_-(t) = S_L^-(0, t) B_-(t)` for `k ≠ 0`. -/
theorem electronResidual_eq_propagator_symmVec (p : ElectronParams)
    (s : ElectronLinearizedSolution p) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    electronResidual p s k ξ t = electronPropagator p k ξ 0 t (s.symmVec k ξ t) := by
  have hh := electron_continuous_H k (hk := hk) ξ
  have hm := electron_continuous_M p k ξ
  have hp := electron_continuous_P p hk ξ
  have hint : IntervalIntegrable
      (fun τ ↦ electronPropagator p k ξ t τ (electronForcingVec k ξ τ)) volume 0 t :=
    (continuous_electronPropagator_forcing p hk ξ t).intervalIntegrable 0 t
  rw [electronResidual_def, s.symmVec_duhamel hk ξ t, map_add]
  congr 1
  · simp only [electronPropagator_def]
    rw [symmPropagator_comp_apply hh hm hp 0 t 0 (s.symmVec k ξ 0),
      symmPropagator_self hh hm hp 0, one_apply_eq_self]
  · simp only [electronPropagator_def]
    rw [symmPropagator_smul_complex _ _ _ hh hm hp 0 t]
    congr 1
    simp only [← electronPropagator_def]
    rw [← (electronPropagator p k ξ 0 t).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [electronPropagator_def]
    exact (symmPropagator_comp_apply hh hm hp 0 t τ (electronForcingVec k ξ τ)).symm

/-- Forward propagator factorization `B_-(t) = S_L^-(t, 0) ℛ_-(t)` for `k ≠ 0`. -/
theorem electron_symmVec_eq_propagator_residual (p : ElectronParams)
    (s : ElectronLinearizedSolution p) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    s.symmVec k ξ t = electronPropagator p k ξ t 0 (electronResidual p s k ξ t) := by
  have hh := electron_continuous_H k (hk := hk) ξ
  have hm := electron_continuous_M p k ξ
  have hp := electron_continuous_P p hk ξ
  have hres := congrArg (electronPropagator p k ξ t 0)
    (electronResidual_eq_propagator_symmVec p s hk ξ t)
  simp only [electronPropagator_def] at hres
  rw [symmPropagator_comp_apply hh hm hp t 0 t (s.symmVec k ξ t),
    symmPropagator_self hh hm hp t, one_apply_eq_self] at hres
  rw [← electronPropagator_def] at hres
  exact hres.symm

end ElectronResidual

/-! ### Frequency-Weighted Residual Norm and Repaired Lower Bound -/

section ResidualLowerBound

/-- Frequency-weighted residual norm squared
`∑' k : ℤ, ∫ ξ, (if k = 0 then 0 else ⟨ξ⟩⁻¹ * symmNormSq (electronResidual p s k ξ t))`. -/
def electronResidualNormSq (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (t : ℝ) : ℝ :=
  ∑' k : ℤ, ∫ ξ : ℝ,
    if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)

/-- Definitional unfolding of `electronResidualNormSq`. -/
theorem electronResidualNormSq_def (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (t : ℝ) :
    electronResidualNormSq p s t =
      ∑' k : ℤ, ∫ ξ : ℝ,
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t) := by
  rfl

/-- Nonnegativity of `electronResidualNormSq`. -/
theorem electronResidualNormSq_nonneg (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (t : ℝ) : 0 ≤ electronResidualNormSq p s t := by
  rw [electronResidualNormSq_def]
  refine tsum_nonneg fun k ↦ integral_nonneg fun ξ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (stripBracket_pos ξ).le) (symmNormSq_nonneg _)

/-- Slice integrability and `ℤ`-summability of the frequency-weighted residual norm squared
under `η_-^{in}, ω_-^{in} ∈ L^2_x H^{-1/2}_y` and `ψ_-^{in} ∈ L^2_x H^{-2}_y`. -/
theorem electronResidual_integrable_summable (p : ElectronParams)
    (s : ElectronLinearizedSolution p)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy)) (t : ℝ) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t))
      volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        if k = 0 then 0 else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) := by
  have hm := p.hm_neg
  have hpi := Real.pi_pos
  have hU := electronNormUpperC_pos p
  have hsum := electron_memStripAnisoSobolev_initSum s hη hω
  obtain ⟨hη_int, hη_sum, _⟩ := electron_aniso_eta_data s hη
  obtain ⟨hψ_int, hψ_sum, _⟩ := electron_aniso_psi_data s hψ
  obtain ⟨hf_int, hf_sum, _⟩ := electron_aniso_sum_data s hsum
  set U : ℝ := electronNormUpperC p
  set wη : ℝ := 2 * U ^ 2 * (1 / p.m_neg)
  set wψ : ℝ := 2 * U ^ 2
  set wf : ℝ := 16 * Real.pi ^ 2 * U ^ 2
  let g₁ : ℤ → ℝ → ℝ := fun k ξ ↦
    wη * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) *
      ‖s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₂ : ℤ → ℝ → ℝ := fun k ξ ↦
    wψ * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-2 : ℝ)) *
      ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
  let g₃ : ℤ → ℝ → ℝ := fun k ξ ↦
    wf * (stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) *
      ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
  let g : ℤ → ℝ → ℝ := fun k ξ ↦ g₁ k ξ + g₂ k ξ + g₃ k ξ
  have hg_int : ∀ k : ℤ, Integrable (g k) volume := fun k ↦
    ((hη_int k).const_mul wη).add ((hψ_int k).const_mul wψ) |>.add ((hf_int k).const_mul wf)
  have hg_part : ∀ k : ℤ, ∫ ξ : ℝ, g k ξ =
      wη * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
        stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
      wψ * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
        stripBracket ξ ^ (2 * (-2 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
      wf * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) *
        stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) *
        ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := fun k ↦ by
    have h1 : Integrable (g₁ k) volume := (hη_int k).const_mul wη
    have h2 : Integrable (g₂ k) volume := (hψ_int k).const_mul wψ
    have h3 : Integrable (g₃ k) volume := (hf_int k).const_mul wf
    have h12 : Integrable (fun ξ ↦ g₁ k ξ + g₂ k ξ) volume := h1.add h2
    dsimp only [g]
    rw [integral_add h12 h3, integral_add h1 h2]
    dsimp only [g₁, g₂, g₃]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, g k ξ) :=
    (((hη_sum.mul_left wη).add (hψ_sum.mul_left wψ)).add (hf_sum.mul_left wf)).congr
      fun k ↦ (hg_part k).symm
  have hnonneg : ∀ k ξ,
      0 ≤ if k = 0 then (0 : ℝ)
        else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t) := fun k ξ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (stripBracket_pos ξ).le) (symmNormSq_nonneg _)
  have hle : ∀ k ξ,
      (if k = 0 then (0 : ℝ)
        else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) ≤ g k ξ := by
    intro k ξ
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, g, g₁, g₂, g₃, Int.cast_zero]
      have hwη : 0 ≤ wη := by positivity
      have hwψ : 0 ≤ wψ := by positivity
      have hwf : 0 ≤ wf := by positivity
      have hb0 := (stripBracket_pos (0 : ℝ)).le
      have hbξ := (stripBracket_pos ξ).le
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact mul_nonneg hwη (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _)
          (Real.rpow_nonneg hbξ _)) (sq_nonneg _))
      · exact mul_nonneg hwψ (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _)
          (Real.rpow_nonneg hbξ _)) (sq_nonneg _))
      · exact mul_nonneg hwf (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb0 _)
          (Real.rpow_nonneg hbξ _)) (sq_nonneg _))
    · simp only [hk, ite_false]
      have hbr_pos := stripBracket_pos ξ
      have hbr_one := one_le_stripBracket ξ
      have hbd_res : symmNormSq (electronResidual p s k ξ t) ≤
          U * symmNormSq (s.symmVec k ξ t) := by
        rw [electronResidual_eq_propagator_symmVec p s hk ξ t]
        exact (electronPropagator_normSq_bounds p hk ξ 0 t (s.symmVec k ξ t)).2
      have hbd_sym := electron_symmVec_normSq_le p s hk ξ t
      have hbd_zero := electron_symmNormSq_zero_le p s hk ξ
      have hw1 : (stripBracket ξ)⁻¹ * stripBracket ξ ^ (-1 : ℝ) ≤
          stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) := by
        rw [mul_zero, Real.rpow_zero, one_mul, ← Real.rpow_neg_one (stripBracket ξ),
          ← Real.rpow_add hbr_pos, show (-1 : ℝ) + (-1 : ℝ) = -2 by norm_num,
          show (2 * -(1 / 2 : ℝ) : ℝ) = -1 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le hbr_one (by norm_num)
      have hw2 : (stripBracket ξ)⁻¹ * stripBracket ξ ^ (-3 : ℝ) =
          stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-2 : ℝ)) := by
        rw [mul_zero, Real.rpow_zero, one_mul, ← Real.rpow_neg_one (stripBracket ξ),
          ← Real.rpow_add hbr_pos]
        congr 1; norm_num
      have hw3 : (stripBracket ξ)⁻¹ =
          stripBracket (k : ℝ) ^ (2 * (0 : ℝ)) * stripBracket ξ ^ (2 * (-(1 / 2 : ℝ))) := by
        rw [mul_zero, Real.rpow_zero, one_mul, ← Real.rpow_neg_one (stripBracket ξ)]
        congr 1; norm_num
      have hcomb : symmNormSq (electronResidual p s k ξ t) ≤
          wη * (stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
            wψ * (stripBracket ξ ^ (-3 : ℝ) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
            wf * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
        calc symmNormSq (electronResidual p s k ξ t)
            ≤ U * symmNormSq (s.symmVec k ξ t) := hbd_res
          _ ≤ U * (2 * U * symmNormSq (s.symmVec k ξ 0) +
                16 * Real.pi ^ 2 * U *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd_sym hU.le
          _ ≤ U * (2 * U * ((1 / p.m_neg) * stripBracket ξ ^ (-1 : ℝ) *
                  ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
                stripBracket ξ ^ (-3 : ℝ) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
                16 * Real.pi ^ 2 * U *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
              gcongr
          _ = _ := by dsimp only [wη, wψ, wf]; ring
      calc (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)
          ≤ (stripBracket ξ)⁻¹ *
              (wη * (stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
                wψ * (stripBracket ξ ^ (-3 : ℝ) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
                wf * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hbr_pos.le)
        _ = wη * (((stripBracket ξ)⁻¹ * stripBracket ξ ^ (-1 : ℝ)) *
                ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
              wψ * (((stripBracket ξ)⁻¹ * stripBracket ξ ^ (-3 : ℝ)) *
                ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
              wf * ((stripBracket ξ)⁻¹ *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by ring
        _ ≤ g₁ k ξ + g₂ k ξ + g₃ k ξ := by
            dsimp only [g₁, g₂, g₃]
            rw [hw2]
            nth_rw 2 [hw3]
            gcongr
  have hmeas : ∀ k : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦
      if k = 0 then (0 : ℝ)
        else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) volume := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [aestronglyMeasurable_const]
    · simp only [hk, ite_false]
      have hprop_c : Continuous (fun ξ : ℝ ↦ electronPropagator p k ξ 0 t) :=
        (contDiff_two_electronPropagator_right p hk t).continuous.comp
          (continuous_const.prodMk continuous_id)
      have hα_c : Continuous (fun ξ : ℝ ↦ stripAlpha t k ξ) :=
        electron_continuous_stripAlpha_xi t k
      have hα_neg14 : Continuous (fun ξ : ℝ ↦ ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hα_c.rpow_const fun ξ ↦ Or.inl (stripAlpha_pos t hk ξ).ne')
      have hα_neg34 : Continuous (fun ξ : ℝ ↦ ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hα_c.rpow_const fun ξ ↦ Or.inl (stripAlpha_pos t hk ξ).ne')
      have hsym_c : Continuous (fun ξ : ℝ ↦ s.symmVec k ξ t) := by
        have heq : (fun ξ : ℝ ↦ s.symmVec k ξ t) = fun ξ ↦
            ((Real.sqrt (1 / p.m_neg) : ℂ) *
                ((stripAlpha t k ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagEta t k ξ,
              ((stripAlpha t k ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * s.fourierLagPsi t k ξ) :=
          funext fun ξ ↦ s.symmVec_apply k ξ t
        rw [heq]
        exact ((continuous_const.mul hα_neg14).mul (s.continuous_fourierLagEta t k)).prodMk
          (hα_neg34.mul (s.continuous_fourierLagPsi t k))
      have hres_eq : (fun ξ : ℝ ↦ electronResidual p s k ξ t) =
          fun ξ ↦ electronPropagator p k ξ 0 t (s.symmVec k ξ t) :=
        funext fun ξ ↦ electronResidual_eq_propagator_symmVec p s hk ξ t
      have hres_c : Continuous (fun ξ : ℝ ↦ electronResidual p s k ξ t) := by
        rw [hres_eq]; exact hprop_c.clm_apply hsym_c
      have hnorm_c : Continuous (fun v : ℂ × ℂ ↦ symmNormSq v) := by
        have heq : symmNormSq = fun v : ℂ × ℂ ↦ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := funext symmNormSq_def
        rw [heq]
        exact (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
      have hbr_c : Continuous (fun ξ : ℝ ↦ stripBracket ξ) := by
        have heq : stripBracket = fun ξ : ℝ ↦ Real.sqrt (1 + ξ ^ 2) := funext stripBracket_def
        rw [heq]
        exact Real.continuous_sqrt.comp (by fun_prop)
      exact ((hbr_c.inv₀ fun ξ ↦ (stripBracket_pos ξ).ne').mul
        (hnorm_c.comp hres_c)).aestronglyMeasurable
  have hcomp := tsum_integral_mono_of_nonneg hnonneg hle hmeas hg_int hg_sum
  exact ⟨hcomp.1, hcomp.2.1⟩

private lemma electronNormLowerC_le_one (p : ElectronParams) :
    electronNormLowerC p ≤ 1 := by
  have hΛ : 1 ≤ electronLambdaUpperC p := electronLambdaUpperC_ge_one p
  have h1 : (electronLambdaUpperC p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
  have h1_nn : 0 ≤ (electronLambdaUpperC p)⁻¹ := inv_nonneg.2 (zero_le_one.trans hΛ)
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsub_pos : 0 < 1 - Real.sqrt 2 / 4 := by linarith
  have hadd_pos : 0 < 1 + Real.sqrt 2 / 4 := by positivity
  have h2 : (1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4) ≤ 1 :=
    (div_le_one hadd_pos).2 (by linarith [Real.sqrt_nonneg 2])
  have h2_nn : 0 ≤ (1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4) :=
    div_nonneg hsub_pos.le hadd_pos.le
  have hlog : 0 ≤ Real.log (electronLambdaUpperC p) := Real.log_nonneg hΛ
  have hexp_nn : 0 ≤ electronExponentC p := by
    rw [electronExponentC_def]
    exact mul_nonneg (inv_nonneg.2 hsub_pos.le) (by positivity)
  have h3 : Real.exp (-electronExponentC p) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 hexp_nn)
  have h3_nn : 0 ≤ Real.exp (-electronExponentC p) := (Real.exp_pos _).le
  rw [electronNormLowerC_def]
  have h12 : (electronLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) ≤ 1 :=
    (mul_le_mul h1 h2 h2_nn zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h12 h3 h3_nn zero_le_one).trans_eq (one_mul 1)

private lemma electronQueLowerC_sq_le (p : ElectronParams) :
    electronQueLowerC p ^ 2 ≤ electronNormLowerC p / Real.sqrt 2 := by
  have hc_pos := electronNormLowerC_pos p
  have hc_le := electronNormLowerC_le_one p
  have hsqrt2_le : Real.sqrt 2 ≤ 4 := by
    have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hinv : (1 / 4 : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 zero_lt_two) hsqrt2_le
  rw [electronQueLowerC_def]
  calc (electronNormLowerC p / 2) ^ 2
      = electronNormLowerC p * (electronNormLowerC p / 4) := by ring
    _ ≤ 1 * (electronNormLowerC p / 4) :=
        mul_le_mul_of_nonneg_right hc_le (div_nonneg hc_pos.le (by norm_num))
    _ = electronNormLowerC p * (1 / 4) := by ring
    _ ≤ electronNormLowerC p * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hinv hc_pos.le
    _ = electronNormLowerC p / Real.sqrt 2 := by ring

/-- Repaired squared acoustic/irrotational lower bound in terms of `electronResidualNormSq`. -/
theorem electron_que_repaired_sq (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    electronQueLowerC p ^ 2 * stripBracket t * electronResidualNormSq p s t ≤
      stripVecL2Norm (s.helmholtzQ t) ^ 2 + (1 / p.m_neg) * ‖s.etaLp t‖ ^ 2 := by
  obtain ⟨hres_int, hres_sum⟩ := electronResidual_integrable_summable p s hη hω hψ t
  obtain ⟨hqt_int, hqt_sum, hqt_eq⟩ := electron_qt_eta_normSq_eq s havg_eta havg_psi havg_omega t
  set C : ℝ := electronQueLowerC p ^ 2 * stripBracket t
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) (stripBracket_pos t).le
  have hc_sq := electronQueLowerC_sq_le p
  have hpt : ∀ k ξ,
      C * (if k = 0 then (0 : ℝ)
        else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) ≤
      (if k = 0 then (0 : ℝ) else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) := by
    intro k ξ
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false]
      have hbr_pos := stripBracket_pos ξ
      have hbt_pos := stripBracket_pos t
      have hα_ge := sqrt_stripAlpha_ge hk t ξ
      have hprop_lb := (electronPropagator_normSq_bounds p hk ξ t 0
        (electronResidual p s k ξ t)).1
      rw [← electron_symmVec_eq_propagator_residual p s hk ξ t] at hprop_lb
      have hres_nn : 0 ≤ (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t) :=
        mul_nonneg (inv_nonneg.2 hbr_pos.le) (symmNormSq_nonneg _)
      calc C * ((stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t))
          ≤ (electronNormLowerC p / Real.sqrt 2 * stripBracket t) *
              ((stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) := by
            dsimp only [C]
            gcongr
        _ = (stripBracket t / (Real.sqrt 2 * stripBracket ξ)) *
              (electronNormLowerC p * symmNormSq (electronResidual p s k ξ t)) := by ring
        _ ≤ Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) :=
            mul_le_mul hα_ge hprop_lb
              (mul_nonneg (electronNormLowerC_pos p).le (symmNormSq_nonneg _))
              (Real.sqrt_nonneg _)
  have hint_le : ∀ k : ℤ,
      C * (∫ ξ : ℝ, if k = 0 then (0 : ℝ)
        else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) ≤
      ∫ ξ : ℝ, if k = 0 then (0 : ℝ)
        else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) := fun k ↦ by
    rw [← integral_const_mul]
    exact integral_mono ((hres_int k).const_mul C) (hqt_int k) (hpt k)
  calc electronQueLowerC p ^ 2 * stripBracket t * electronResidualNormSq p s t
      = ∑' k : ℤ, C * (∫ ξ : ℝ, if k = 0 then (0 : ℝ)
          else (stripBracket ξ)⁻¹ * symmNormSq (electronResidual p s k ξ t)) := by
        rw [electronResidualNormSq_def, ← tsum_mul_left]
    _ ≤ ∑' k : ℤ, ∫ ξ : ℝ, if k = 0 then (0 : ℝ)
          else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) :=
        Summable.tsum_le_tsum hint_le (hres_sum.mul_left C) hqt_sum
    _ = stripVecL2Norm (s.helmholtzQ t) ^ 2 + (1 / p.m_neg) * ‖s.etaLp t‖ ^ 2 := hqt_eq.symm

/-- Repaired acoustic/irrotational `⟨t⟩^{1/2}` lower bound in terms of
`Real.sqrt (electronResidualNormSq p s t)`. -/
theorem electron_que_repaired (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev 0 (-2 : ℝ) (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    electronQueLowerC p * Real.sqrt (stripBracket t) *
        Real.sqrt (electronResidualNormSq p s t) ≤
      stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖ := by
  set A := stripVecL2Norm (s.helmholtzQ t)
  set B := Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖
  have hA : 0 ≤ A := stripVecL2Norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq : (electronQueLowerC p * Real.sqrt (stripBracket t) *
      Real.sqrt (electronResidualNormSq p s t)) ^ 2 ≤ (A + B) ^ 2 := by
    calc (electronQueLowerC p * Real.sqrt (stripBracket t) *
          Real.sqrt (electronResidualNormSq p s t)) ^ 2
        = electronQueLowerC p ^ 2 * Real.sqrt (stripBracket t) ^ 2 *
            Real.sqrt (electronResidualNormSq p s t) ^ 2 := by ring
      _ = electronQueLowerC p ^ 2 * stripBracket t * electronResidualNormSq p s t := by
          rw [Real.sq_sqrt (stripBracket_pos t).le,
            Real.sq_sqrt (electronResidualNormSq_nonneg p s t)]
      _ ≤ stripVecL2Norm (s.helmholtzQ t) ^ 2 + (1 / p.m_neg) * ‖s.etaLp t‖ ^ 2 :=
          electron_que_repaired_sq p s havg_eta havg_psi havg_omega hη hω hψ t
      _ = A ^ 2 + B ^ 2 := by
          dsimp only [A, B]
          rw [mul_pow, Real.sq_sqrt (one_div_pos.2 p.hm_neg).le]
      _ ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB]
  exact le_of_sq_le_sq hsq (add_nonneg hA hB)

/-- At `t = 0`, the initial-data anisotropic Sobolev lower bound of Theorem `\ref{eeth:que}`
holds unconditionally with `η_-^{in} ∈ L^2_x H^{-1/2}_y` and `ψ_-^{in} ∈ H^{-3/2}_x H^{-2}_y`. -/
theorem electron_que_at_zero (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta))
    (hψ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitDivC s.ux s.uy)) :
    electronQueLowerC p *
        (Real.sqrt (1 / p.m_neg) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ +
          ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖) ≤
      stripVecL2Norm (s.helmholtzQ 0) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp 0‖ := by
  have hm := p.hm_neg
  have hzero := (s.zero_x_mean_of_div_curl havg_eta havg_psi havg_omega).1
  obtain ⟨hη_int, hη_sum, hη_tsum⟩ := electron_aniso_eta_data s hη
  obtain ⟨hψ_int, hψ_sum, hψ_tsum⟩ := electron_aniso_psi_data s hψ
  obtain ⟨hqt_int, hqt_sum, hqt_eq⟩ := electron_qt_eta_normSq_eq s havg_eta havg_psi havg_omega 0
  set Nη := ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖
  set Nψ := ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖
  let f₁ : ℤ → ℝ → ℝ := fun k ξ ↦
    if k = 0 then 0 else (1 / p.m_neg) * (stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2)
  let f₂ : ℤ → ℝ → ℝ := fun k ξ ↦
    if k = 0 then 0
    else stripBracket (k : ℝ) ^ (-3 : ℝ) * stripBracket ξ ^ (-4 : ℝ) *
      ‖s.fourierLagPsi 0 k ξ‖ ^ 2
  have hf₁_int : ∀ k : ℤ, Integrable (f₁ k) volume := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [f₁]
    · simp only [f₁, hk, ite_false]
      refine ((hη_int k).const_mul (1 / p.m_neg)).congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [mul_zero, Real.rpow_zero, one_mul, show (2 * -(1 / 2 : ℝ) : ℝ) = -1 by norm_num]
  have hf₂_int : ∀ k : ℤ, Integrable (f₂ k) volume := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [f₂]
    · simp only [f₂, hk, ite_false]
      refine (hψ_int k).congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [show (2 * -(3 / 2 : ℝ) : ℝ) = -3 by norm_num, show (2 * (-2 : ℝ) : ℝ) = -4 by norm_num]
  have hf₁_tsum : (1 / p.m_neg) * Nη ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, f₁ k ξ := by
    rw [hη_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagEta 0 0 ξ = 0 := fun ξ ↦ (hzero 0 ξ).1
      simp only [f₁, ite_true, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, integral_zero]
    · simp only [f₁, hk, ite_false, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [mul_zero, Real.rpow_zero, one_mul, show (2 * -(1 / 2 : ℝ) : ℝ) = -1 by norm_num]
  have hf₂_tsum : Nψ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, f₂ k ξ := by
    rw [hψ_tsum]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagPsi 0 0 ξ = 0 := fun ξ ↦ (hzero 0 ξ).2.2
      simp only [f₂, ite_true, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, integral_zero]
    · simp only [f₂, hk, ite_false]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [show (2 * -(3 / 2 : ℝ) : ℝ) = -3 by norm_num, show (2 * (-2 : ℝ) : ℝ) = -4 by norm_num]
  have hf₁_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, f₁ k ξ) := by
    refine (hη_sum.mul_left (1 / p.m_neg)).congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagEta 0 0 ξ = 0 := fun ξ ↦ (hzero 0 ξ).1
      simp only [f₁, ite_true, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, integral_zero]
    · simp only [f₁, hk, ite_false, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [mul_zero, Real.rpow_zero, one_mul, show (2 * -(1 / 2 : ℝ) : ℝ) = -1 by norm_num]
  have hf₂_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, f₂ k ξ) := by
    refine hψ_sum.congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagPsi 0 0 ξ = 0 := fun ξ ↦ (hzero 0 ξ).2.2
      simp only [f₂, ite_true, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, integral_zero]
    · simp only [f₂, hk, ite_false]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [show (2 * -(3 / 2 : ℝ) : ℝ) = -3 by norm_num, show (2 * (-2 : ℝ) : ℝ) = -4 by norm_num]
  have hpt : ∀ k ξ, f₁ k ξ + f₂ k ξ ≤
      if k = 0 then (0 : ℝ) else Real.sqrt (stripAlpha 0 k ξ) * symmNormSq (s.symmVec k ξ 0) := by
    intro k ξ
    by_cases hk : k = 0
    · subst hk; simp [f₁, f₂]
    · simp only [f₁, f₂, hk, ite_false, electron_sqrt_stripAlpha_mul_symmNormSq_eq p s hk ξ 0]
      have hbrξ := stripBracket_pos ξ
      have hbrk := stripBracket_pos (k : ℝ)
      have hξ1 : stripBracket ξ ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ (one_le_stripBracket ξ)
      have hα0 := stripAlpha_pos 0 hk ξ
      have hα_le : stripAlpha 0 k ξ ≤ stripBracket (k : ℝ) ^ 3 * stripBracket ξ ^ 4 := by
        have hk2 : stripBracket (k : ℝ) ^ 2 ≤ stripBracket (k : ℝ) ^ 3 :=
          pow_le_pow_right₀ (one_le_stripBracket _) (by decide)
        have hξ2 : stripBracket ξ ^ 2 ≤ stripBracket ξ ^ 4 :=
          pow_le_pow_right₀ (one_le_stripBracket _) (by decide)
        calc stripAlpha 0 k ξ
            = (k : ℝ) ^ 2 + ξ ^ 2 := by simp [stripAlpha_apply]
          _ ≤ (1 + (k : ℝ) ^ 2) * (1 + ξ ^ 2) := by nlinarith [sq_nonneg (k : ℝ), sq_nonneg ξ]
          _ = stripBracket (k : ℝ) ^ 2 * stripBracket ξ ^ 2 := by
              rw [stripBracket_sq, stripBracket_sq]
          _ ≤ stripBracket (k : ℝ) ^ 3 * stripBracket ξ ^ 4 := mul_le_mul hk2 hξ2 (by positivity)
              (by positivity)
      have hα_inv : stripBracket (k : ℝ) ^ (-3 : ℝ) * stripBracket ξ ^ (-4 : ℝ) ≤
          (stripAlpha 0 k ξ)⁻¹ := by
        have hinv := inv_anti₀ hα0 hα_le
        have hk_eq : stripBracket (k : ℝ) ^ (-3 : ℝ) = (stripBracket (k : ℝ) ^ 3)⁻¹ := by
          rw [Real.rpow_neg hbrk.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hξ_eq : stripBracket ξ ^ (-4 : ℝ) = (stripBracket ξ ^ 4)⁻¹ := by
          rw [Real.rpow_neg hbrξ.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hk_eq, hξ_eq, ← mul_inv]
        exact hinv
      have h1 : (1 / p.m_neg) * (stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) ≤
          (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hξ1)
          (one_div_pos.2 hm).le
      have h2 : stripBracket (k : ℝ) ^ (-3 : ℝ) * stripBracket ξ ^ (-4 : ℝ) *
            ‖s.fourierLagPsi 0 k ξ‖ ^ 2 ≤ (stripAlpha 0 k ξ)⁻¹ * ‖s.fourierLagPsi 0 k ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hα_inv (sq_nonneg _)
      linarith
  have hint_le : ∀ k : ℤ, (∫ ξ : ℝ, f₁ k ξ) + (∫ ξ : ℝ, f₂ k ξ) ≤
      ∫ ξ : ℝ, if k = 0 then (0 : ℝ)
        else Real.sqrt (stripAlpha 0 k ξ) * symmNormSq (s.symmVec k ξ 0) := fun k ↦ by
    rw [← integral_add (hf₁_int k) (hf₂_int k)]
    exact integral_mono ((hf₁_int k).add (hf₂_int k)) (hqt_int k) (hpt k)
  have hsum_le : (1 / p.m_neg) * Nη ^ 2 + Nψ ^ 2 ≤
      stripVecL2Norm (s.helmholtzQ 0) ^ 2 + (1 / p.m_neg) * ‖s.etaLp 0‖ ^ 2 := by
    calc (1 / p.m_neg) * Nη ^ 2 + Nψ ^ 2
        = (∑' k : ℤ, ∫ ξ : ℝ, f₁ k ξ) + ∑' k : ℤ, ∫ ξ : ℝ, f₂ k ξ := by
          rw [hf₁_tsum, hf₂_tsum]
      _ = ∑' k : ℤ, ((∫ ξ : ℝ, f₁ k ξ) + ∫ ξ : ℝ, f₂ k ξ) := (hf₁_sum.tsum_add hf₂_sum).symm
      _ ≤ ∑' k : ℤ, ∫ ξ : ℝ, if k = 0 then (0 : ℝ)
            else Real.sqrt (stripAlpha 0 k ξ) * symmNormSq (s.symmVec k ξ 0) :=
          Summable.tsum_le_tsum hint_le (hf₁_sum.add hf₂_sum) hqt_sum
      _ = stripVecL2Norm (s.helmholtzQ 0) ^ 2 + (1 / p.m_neg) * ‖s.etaLp 0‖ ^ 2 := hqt_eq.symm
  have hc_le : 2 * electronQueLowerC p ^ 2 ≤ 1 := by
    have h1 := electronNormLowerC_le_one p
    have h0 := (electronNormLowerC_pos p).le
    rw [electronQueLowerC_def]
    nlinarith
  have hsq : (electronQueLowerC p * (Real.sqrt (1 / p.m_neg) * Nη + Nψ)) ^ 2 ≤
      (stripVecL2Norm (s.helmholtzQ 0) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp 0‖) ^ 2 := by
    have hA : 0 ≤ stripVecL2Norm (s.helmholtzQ 0) := stripVecL2Norm_nonneg _
    have hB : 0 ≤ Real.sqrt (1 / p.m_neg) * ‖s.etaLp 0‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hN : 0 ≤ (1 / p.m_neg) * Nη ^ 2 + Nψ ^ 2 := by positivity
    calc (electronQueLowerC p * (Real.sqrt (1 / p.m_neg) * Nη + Nψ)) ^ 2
        = electronQueLowerC p ^ 2 * (Real.sqrt (1 / p.m_neg) * Nη + Nψ) ^ 2 := by ring
      _ ≤ electronQueLowerC p ^ 2 *
            (2 * ((Real.sqrt (1 / p.m_neg) * Nη) ^ 2 + Nψ ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (Real.sqrt (1 / p.m_neg) * Nη - Nψ)]
      _ = (2 * electronQueLowerC p ^ 2) * ((1 / p.m_neg) * Nη ^ 2 + Nψ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (one_div_pos.2 hm).le]; ring
      _ ≤ 1 * ((1 / p.m_neg) * Nη ^ 2 + Nψ ^ 2) := mul_le_mul_of_nonneg_right hc_le hN
      _ ≤ stripVecL2Norm (s.helmholtzQ 0) ^ 2 + (1 / p.m_neg) * ‖s.etaLp 0‖ ^ 2 := by
          linarith
      _ = stripVecL2Norm (s.helmholtzQ 0) ^ 2 + (Real.sqrt (1 / p.m_neg) * ‖s.etaLp 0‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (one_div_pos.2 hm).le]
      _ ≤ (stripVecL2Norm (s.helmholtzQ 0) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp 0‖) ^ 2 := by
          nlinarith [mul_nonneg hA hB]
  exact le_of_sq_le_sq hsq (add_nonneg (stripVecL2Norm_nonneg _) (by positivity))

end ResidualLowerBound

/-! ### Refutation of Theorem `\ref{eeth:que}` and Non-Vacuity Witness -/

section Case2Refutation

/-- Counterexample witness for Theorem `\ref{eeth:que}` (`main.tex:319-325, 824`):
`electronVanishingWavepacket p` yields a smooth zero-$x$-mean solution `s` with all initial
anisotropic and isotropic Sobolev norms strictly positive and `s.helmholtzP t₀ ≠ 0` at some
`t₀ > 0`, yet no positive time-independent constant `C > 0` can satisfy
`C * √⟨t⟩ ≤ ‖Q[u_-](t)‖ + √(1 / m_-) ‖η_-(t)‖` for all `t ≥ 0`. -/
theorem electron_lower_bound_not_timeIndependent (p : ElectronParams) :
    ∃ (s : ElectronLinearizedSolution p) (t₀ : ℝ), 0 < t₀ ∧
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
      ∀ C : ℝ, 0 < C →
        ¬ (∀ t : ℝ, 0 ≤ t →
          C * Real.sqrt (stripBracket t) ≤
            stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖) := by
  obtain ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, haniso_all, hiso_all,
    haniso_pos, hiso_pos, hQ0, hη0, hPne⟩ := electronVanishingWavepacket p
  refine ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, haniso_all, hiso_all,
    haniso_pos, hiso_pos, hPne, fun C hC hbd ↦ ?_⟩
  have hle := hbd t₀ ht₀.le
  rw [hQ0, hη0, stripVecL2Norm_apply] at hle
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, mul_zero] at hle
  have hpos : 0 < C * Real.sqrt (stripBracket t₀) :=
    mul_pos hC (Real.sqrt_pos.2 (stripBracket_pos t₀))
  linarith

/-- Formal refutation of Theorem `\ref{eeth:que}` (`main.tex:319-325, 824`): no positive function
`C_in` of the initial-data Sobolev norms `‖η_-^{in}‖_{L^2_x H^{-1/2}_y}`,
`‖ψ_-^{in}‖_{H^{-3/2}_x H^{-2}_y}`, and `‖ω_-^{in}‖_{L^2_x H^{-1/2}_y}` can serve as a global
`⟨t⟩^{1/2}` lower-bound prefactor for all zero-$x$-mean smooth solutions and all `t ≥ 0`. -/
theorem electron_lower_bound_not_initialNormFunction (p : ElectronParams)
    (C_in : ℝ → ℝ → ℝ → ℝ)
    (hC_pos : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 < C_in a b c) :
    ¬ (∀ (s : ElectronLinearizedSolution p),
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
          stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖) := by
  intro hclaim
  obtain ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, haniso_all, _, haniso_pos, _,
    hQ0, hη0, _⟩ := electronVanishingWavepacket p
  have hη : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitEtaC s.eta) :=
    (haniso_all 0 (-(1 / 2 : ℝ))).1
  have hψ₀ : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitDivC s.ux s.uy) :=
    (haniso_all 0 (-(1 / 2 : ℝ))).2.1
  have hω : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitOmegaC s.ux s.uy) :=
    (haniso_all 0 (-(1 / 2 : ℝ))).2.2.1
  have hf₀ : MemStripAnisoSobolev 0 (-(1 / 2 : ℝ)) (stripInitSumC s.eta s.ux s.uy) :=
    (haniso_all 0 (-(1 / 2 : ℝ))).2.2.2
  have hη₁ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitEtaC s.eta) :=
    (haniso_all (-(3 / 2 : ℝ)) (-2 : ℝ)).1
  have hψ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitDivC s.ux s.uy) :=
    (haniso_all (-(3 / 2 : ℝ)) (-2 : ℝ)).2.1
  have hω₁ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitOmegaC s.ux s.uy) :=
    (haniso_all (-(3 / 2 : ℝ)) (-2 : ℝ)).2.2.1
  have hf₁ : MemStripAnisoSobolev (-(3 / 2 : ℝ)) (-2 : ℝ) (stripInitSumC s.eta s.ux s.uy) :=
    (haniso_all (-(3 / 2 : ℝ)) (-2 : ℝ)).2.2.2
  have ha_pos : 0 < ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ :=
    (haniso_pos 0 (-(1 / 2 : ℝ)) hη hψ₀ hω hf₀).1
  have hb_pos : 0 < ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ :=
    (haniso_pos (-(3 / 2 : ℝ)) (-2 : ℝ) hη₁ hψ hω₁ hf₁).2.1
  have hc_pos : 0 < ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ :=
    (haniso_pos 0 (-(1 / 2 : ℝ)) hη hψ₀ hω hf₀).2.2.1
  have hC := hC_pos _ _ _ ha_pos hb_pos hc_pos
  have hle := hclaim s havg_eta havg_psi havg_omega hη hω hψ t₀ ht₀.le
  rw [hQ0, hη0, stripVecL2Norm_apply] at hle
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, mul_zero] at hle
  have hpos : 0 < C_in ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖
      ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖
      ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ *
      Real.sqrt (stripBracket t₀) :=
    mul_pos hC (Real.sqrt_pos.2 (stripBracket_pos t₀))
  linarith

/-- Non-vacuity witness for the standing zero-$x$-mean, Sobolev regularity, norm-positivity, and
non-degeneracy hypotheses of `electron_uqp`, `electron_que_repaired`, `electron_que_at_zero`,
and Theorem `\ref{eeth:que}`. -/
theorem electronStability_hypotheses_nonvacuous (p : ElectronParams) :
    ∃ s : ElectronLinearizedSolution p,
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
      (∃ t₀ : ℝ, 0 < t₀ ∧ s.helmholtzP t₀ ≠ 0) := by
  obtain ⟨s, t₀, ht₀, havg_eta, havg_psi, havg_omega, haniso_all, hiso_all,
    haniso_pos, hiso_pos, _, _, hPne⟩ := electronVanishingWavepacket p
  exact ⟨s, havg_eta, havg_psi, havg_omega, haniso_all, hiso_all,
    haniso_pos, hiso_pos, ⟨t₀, ht₀, hPne⟩⟩

end Case2Refutation

end Papers.arxiv_2401_17102

end
