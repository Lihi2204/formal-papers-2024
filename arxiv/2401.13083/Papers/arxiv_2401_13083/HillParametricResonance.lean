module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leia Barrowes, Fred C. Adams, Anthony M.
   Bloch, John T. Giblin,, Scott Watson, "Generalized Models for Inflationary Preheating:
   Oscillations and Symmetries", arXiv:2401.13083 (v3), https://arxiv.org/abs/2401.13083, DOI:
   https://doi.org/10.1103/PhysRevD.110.123511. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2401_13083.InflatonOscillator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.ODE.Wronskian
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Hill's Equation Reduction, Transfer Matrix Symmetry, and Floquet Growth Rate

Formalizes Sections 3.2 and 4 of Barrowes–Adams–Bloch–Giblin–Watson (`arXiv:2401.13083v3`):
rescaling of the trilinear reheating mode equation to Hill's equation
(`isReheatingModeSol_iff_isHillSol`), expanding quartic parameter trajectories
(`quarticExpandingA_eq_of_ne_zero`, `strictMono_quarticExpandingQ`) and oscillation count
(`quarticOscillationCount_eq`), principal solutions with initial conditions
(`hillPrincipalSol₁_zero`, `hillPrincipalSol₂_zero`, `deriv_hillPrincipalSol₁_zero`,
`deriv_hillPrincipalSol₂_zero`) and transfer matrix unimodularity
(`det_hillPrincipalMatrix_eq_one`, `hillSol_cycle_transfer`), midpoint symmetry `u₁(T) = u₂'(T)`
(`hillPrincipalMatrix_midpoint_symm`, `mixedDuffingHillForcing_midpoint_symm`,
`quarticTrialHillForcing_midpoint_symm`), stability for `|h| < 1`
(`floquet_stability_of_abs_lt_one`), and exponential growth rate `log |λ_max| / T` for `|h| > 1`
(`symmetricTransferMatrix_eigenvalues`, `floquet_asymptotic_growth_rate`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13083

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Matrix Matrix.Norms.Operator

/-! ### 1. Reheating Mode Hill Reduction -/

/-- Reheating mode ODE `χ'' + (k² + m_χ² + 2 σ Φbar φR(ω t)) χ = 0`. -/
def IsReheatingModeSol (k mChi sigma amp omega : ℝ) (φR χ : ℝ → ℝ) : Prop :=
  ∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
    (∀ t, HasDerivAt χ' (-((k ^ 2 + mChi ^ 2 + 2 * sigma * amp * φR (omega * t)) * χ t)) t)

/-- Definitional equality for `IsReheatingModeSol`. -/
theorem isReheatingModeSol_def (k mChi sigma amp omega : ℝ) (φR χ : ℝ → ℝ) :
    IsReheatingModeSol k mChi sigma amp omega φR χ =
      (∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
        (∀ t, HasDerivAt χ'
          (-((k ^ 2 + mChi ^ 2 + 2 * sigma * amp * φR (omega * t)) * χ t)) t)) := (rfl)

/-- Characterization of `IsReheatingModeSol`. -/
@[simp]
theorem isReheatingModeSol_iff (k mChi sigma amp omega : ℝ) (φR χ : ℝ → ℝ) :
    IsReheatingModeSol k mChi sigma amp omega φR χ ↔
      ∃ χ' : ℝ → ℝ, (∀ t, HasDerivAt χ (χ' t) t) ∧
        (∀ t, HasDerivAt χ'
          (-((k ^ 2 + mChi ^ 2 + 2 * sigma * amp * φR (omega * t)) * χ t)) t) := Iff.rfl

/-- General Hill equation solution predicate `u'' + Ω²(t) u = 0`. -/
def IsHillSol (Ωsq : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧ (∀ t, HasDerivAt u' (-(Ωsq t * u t)) t)

/-- Definitional equality for `IsHillSol`. -/
theorem isHillSol_def (Ωsq : ℝ → ℝ) (u : ℝ → ℝ) :
    IsHillSol Ωsq u =
      (∃ u' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧
        (∀ t, HasDerivAt u' (-(Ωsq t * u t)) t)) := (rfl)

/-- Characterization of `IsHillSol`. -/
@[simp]
theorem isHillSol_iff (Ωsq : ℝ → ℝ) (u : ℝ → ℝ) :
    IsHillSol Ωsq u ↔
      ∃ u' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧
        (∀ t, HasDerivAt u' (-(Ωsq t * u t)) t) := Iff.rfl

/-- Dimensionless Hill frequency parameter `A_k = 4 (k² + m_χ²) / ω²`. -/
def hillFreqParam (k mChi omega : ℝ) : ℝ := 4 / omega ^ 2 * (k ^ 2 + mChi ^ 2)

/-- Definitional equality for `hillFreqParam`. -/
theorem hillFreqParam_def (k mChi omega : ℝ) :
    hillFreqParam k mChi omega = 4 / omega ^ 2 * (k ^ 2 + mChi ^ 2) := (rfl)

/-- Evaluation lemma for `hillFreqParam`. -/
@[simp]
theorem hillFreqParam_apply (k mChi omega : ℝ) :
    hillFreqParam k mChi omega = 4 / omega ^ 2 * (k ^ 2 + mChi ^ 2) := (rfl)

/-- Dimensionless Hill forcing parameter `q = 4 σ Φbar / ω²`. -/
def hillForcingParam (sigma amp omega : ℝ) : ℝ := 4 * sigma * amp / omega ^ 2

/-- Definitional equality for `hillForcingParam`. -/
theorem hillForcingParam_def (sigma amp omega : ℝ) :
    hillForcingParam sigma amp omega = 4 * sigma * amp / omega ^ 2 := (rfl)

/-- Evaluation lemma for `hillForcingParam`. -/
@[simp]
theorem hillForcingParam_apply (sigma amp omega : ℝ) :
    hillForcingParam sigma amp omega = 4 * sigma * amp / omega ^ 2 := (rfl)

/-- Equivalence between the physical reheating mode ODE and the rescaled Hill equation under
`τ = ω t / 2`. -/
theorem isReheatingModeSol_iff_isHillSol {k mChi sigma amp omega : ℝ} (hω : omega ≠ 0)
    (φR ψ : ℝ → ℝ) :
    IsReheatingModeSol k mChi sigma amp omega φR (fun t ↦ ψ (omega * t / 2)) ↔
      IsHillSol (fun τ ↦
        hillFreqParam k mChi omega + 2 * hillForcingParam sigma amp omega * φR (2 * τ)) ψ := by
  set c : ℝ := omega / 2
  have hc : c ≠ 0 := div_ne_zero hω two_ne_zero
  rw [isReheatingModeSol_iff, isHillSol_iff]
  refine ⟨fun ⟨χ', h1, h2⟩ ↦ ⟨fun τ ↦ χ' (τ / c) / c, fun τ ↦ ?_, fun τ ↦ ?_⟩,
    fun ⟨ψ', h1, h2⟩ ↦ ⟨fun t ↦ c * ψ' (c * t), fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have hcomp := (h1 (τ / c)).comp τ ((hasDerivAt_id τ).div_const c)
    have hfun : ((fun t ↦ ψ (omega * t / 2)) ∘ fun x ↦ id x / c) = ψ := by
      ext x; dsimp [c]; field_simp [hω]
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by simp only [one_div]; ring)
  · have hcomp := ((h2 (τ / c)).comp τ ((hasDerivAt_id τ).div_const c)).div_const c
    refine hcomp.congr_deriv ?_
    dsimp [c]; rw [hillFreqParam_apply, hillForcingParam_apply]
    have hmul : omega * (τ / (omega / 2)) = 2 * τ := by field_simp [hω]
    rw [hmul, show 2 * τ / 2 = τ by ring]; field_simp [hω]; ring
  · have hcomp := (h1 (c * t)).comp t ((hasDerivAt_id t).const_mul c)
    have hfun : (ψ ∘ HMul.hMul c) = fun x ↦ ψ (omega * x / 2) := by
      ext x; dsimp [c]; ring_nf
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by simp only [mul_one]; ring)
  · have hcomp := ((h2 (c * t)).comp t ((hasDerivAt_id t).const_mul c)).const_mul c
    refine hcomp.congr_deriv ?_
    dsimp [c]; rw [hillFreqParam_apply, hillForcingParam_apply]
    have hmul : 2 * (omega / 2 * t) = omega * t := by ring
    have harg : omega / 2 * t = omega * t / 2 := by ring
    rw [hmul, harg]; field_simp [hω]; ring

/-! ### 2. Expanding Quartic Trajectory and Oscillation Count -/

/-- Expanding-universe Hill frequency parameter `A(a) = 4 a² (k² / a² + m_χ²) / ω₀²`. -/
def quarticExpandingA (k mChi omega0 a : ℝ) : ℝ :=
  4 * a ^ 2 / omega0 ^ 2 * (k ^ 2 / a ^ 2 + mChi ^ 2)

/-- Definitional equality for `quarticExpandingA`. -/
theorem quarticExpandingA_def (k mChi omega0 a : ℝ) :
    quarticExpandingA k mChi omega0 a = 4 * a ^ 2 / omega0 ^ 2 * (k ^ 2 / a ^ 2 + mChi ^ 2) := (rfl)

/-- Evaluation lemma for `quarticExpandingA`. -/
@[simp]
theorem quarticExpandingA_apply (k mChi omega0 a : ℝ) :
    quarticExpandingA k mChi omega0 a = 4 * a ^ 2 / omega0 ^ 2 * (k ^ 2 / a ^ 2 + mChi ^ 2) := (rfl)

/-- Expanding-universe Hill forcing parameter `q(a) = 4 a σ Φ₀ / ω₀²`. -/
def quarticExpandingQ (sigma amp0 omega0 a : ℝ) : ℝ := 4 * a * sigma * amp0 / omega0 ^ 2

/-- Definitional equality for `quarticExpandingQ`. -/
theorem quarticExpandingQ_def (sigma amp0 omega0 a : ℝ) :
    quarticExpandingQ sigma amp0 omega0 a = 4 * a * sigma * amp0 / omega0 ^ 2 := (rfl)

/-- Evaluation lemma for `quarticExpandingQ`. -/
@[simp]
theorem quarticExpandingQ_apply (sigma amp0 omega0 a : ℝ) :
    quarticExpandingQ sigma amp0 omega0 a = 4 * a * sigma * amp0 / omega0 ^ 2 := (rfl)

/-- Cancellation form `A(a) = 4 (k² + m_χ² a²) / ω₀²` for nonzero scale factor `a`. -/
theorem quarticExpandingA_eq_of_ne_zero (k mChi omega0 : ℝ) {a : ℝ} (ha : a ≠ 0) :
    quarticExpandingA k mChi omega0 a = 4 * (k ^ 2 + mChi ^ 2 * a ^ 2) / omega0 ^ 2 := by
  rw [quarticExpandingA_apply]; field_simp [ha]

/-- Monotone growth of the expanding quartic forcing parameter `q(a)` in `a`. -/
theorem strictMono_quarticExpandingQ {sigma amp0 omega0 : ℝ} (hσ : 0 < sigma) (hamp : 0 < amp0)
    (hω : 0 < omega0) : StrictMono (quarticExpandingQ sigma amp0 omega0) := by
  intro a b hab
  simp only [quarticExpandingQ_apply]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hω)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hab (by norm_num)) hσ) hamp

/-- Total oscillation count `N_osc(a)` accumulated in the expanding quartic phase. -/
theorem quarticOscillationCount_eq {lam amp0 mpl ωtilde a : ℝ} (hlam : 0 < lam) (hamp : 0 < amp0)
    (hmpl : 0 < mpl) (ha : 1 ≤ a) :
    (∫ x in (1 : ℝ)..a,
      (ωtilde * √lam * (amp0 / x)) / (x * (√(8 * Real.pi * lam / 3) * (amp0 / x) ^ 2 / mpl))) =
      ωtilde * √3 / √(8 * Real.pi) * (mpl / amp0) * (a - 1) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_lam : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hsqrt_3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_8pi : 0 < √(8 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : √(8 * Real.pi * lam / 3) = √(8 * Real.pi) * √lam / √3 := by
    rw [show 8 * Real.pi * lam / 3 = (8 * Real.pi * lam) / 3 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hint :
      (∫ x in (1 : ℝ)..a,
        (ωtilde * √lam * (amp0 / x)) / (x * (√(8 * Real.pi * lam / 3) * (amp0 / x) ^ 2 / mpl))) =
      ∫ x in (1 : ℝ)..a, (ωtilde * √3 / √(8 * Real.pi) * (mpl / amp0)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha] at hx
    have hx_ne : x ≠ 0 := by linarith [hx.1]
    rw [hsqrt_eq]
    field_simp [hx_ne, hamp.ne', hmpl.ne', hsqrt_lam.ne', hsqrt_3.ne', hsqrt_8pi.ne']
  rw [hint, intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### 3. Principal Solutions, Transfer Matrix, Unimodularity, and Midpoint Symmetry -/

/-- Fundamental (principal) transfer matrix `M(t)` of `u'' + Ω²(t) u = 0` via `dysonSeriesLeft`. -/
def hillPrincipalMatrix (Ωsq : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) t

/-- Definitional equality for `hillPrincipalMatrix`. -/
theorem hillPrincipalMatrix_def (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalMatrix Ωsq t = TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) t := (rfl)

/-- Evaluation lemma for `hillPrincipalMatrix`. -/
@[simp]
theorem hillPrincipalMatrix_apply (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalMatrix Ωsq t = TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) t := (rfl)

/-- First principal solution `u₁(t) = M(t)₀₀`, satisfying `u₁(0) = 1`, `u₁'(0) = 0`. -/
def hillPrincipalSol₁ (Ωsq : ℝ → ℝ) (t : ℝ) : ℝ := hillPrincipalMatrix Ωsq t 0 0

/-- Definitional equality for `hillPrincipalSol₁`. -/
theorem hillPrincipalSol₁_def (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalSol₁ Ωsq t = hillPrincipalMatrix Ωsq t 0 0 := (rfl)

/-- Evaluation lemma for `hillPrincipalSol₁`. -/
@[simp]
theorem hillPrincipalSol₁_apply (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalSol₁ Ωsq t = hillPrincipalMatrix Ωsq t 0 0 := (rfl)

/-- Second principal solution `u₂(t) = M(t)₀₁`, satisfying `u₂(0) = 0`, `u₂'(0) = 1`. -/
def hillPrincipalSol₂ (Ωsq : ℝ → ℝ) (t : ℝ) : ℝ := hillPrincipalMatrix Ωsq t 0 1

/-- Definitional equality for `hillPrincipalSol₂`. -/
theorem hillPrincipalSol₂_def (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalSol₂ Ωsq t = hillPrincipalMatrix Ωsq t 0 1 := (rfl)

/-- Evaluation lemma for `hillPrincipalSol₂`. -/
@[simp]
theorem hillPrincipalSol₂_apply (Ωsq : ℝ → ℝ) (t : ℝ) :
    hillPrincipalSol₂ Ωsq t = hillPrincipalMatrix Ωsq t 0 1 := (rfl)

/-- Initial value `u₁(0) = 1`. -/
theorem hillPrincipalSol₁_zero (Ωsq : ℝ → ℝ) : hillPrincipalSol₁ Ωsq 0 = 1 := by
  simp [hillPrincipalSol₁_apply, hillPrincipalMatrix_apply]

/-- Initial value `u₂(0) = 0`. -/
theorem hillPrincipalSol₂_zero (Ωsq : ℝ → ℝ) : hillPrincipalSol₂ Ωsq 0 = 0 := by
  simp [hillPrincipalSol₂_apply, hillPrincipalMatrix_apply]

private lemma hasDerivAt_hillCol {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) (j : Fin 2) :
    (∀ t, HasDerivAt (fun s ↦ hillPrincipalMatrix Ωsq s 0 j)
      (hillPrincipalMatrix Ωsq t 1 j) t) ∧
    (∀ t, HasDerivAt (fun s ↦ hillPrincipalMatrix Ωsq s 1 j)
      (-(Ωsq t * hillPrincipalMatrix Ωsq t 0 j)) t) := by
  let v : Fin 2 → ℝ := fun k ↦ if k = j then 1 else 0
  have hcol (s : ℝ) (i : Fin 2) :
      (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) s *ᵥ v) i =
        hillPrincipalMatrix Ωsq s i j := by
    rw [hillPrincipalMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [v]
  have hderiv (t : ℝ) := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
    (Matrix.continuous_hillCompanionMatrix hΩ) v t
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h0 := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hderiv t)
    change HasDerivAt (fun s ↦ (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) s *ᵥ v) 0)
      _ t at h0
    have hfun : (fun s ↦ (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) s *ᵥ v) 0) =
        fun s ↦ hillPrincipalMatrix Ωsq s 0 j := funext fun s ↦ hcol s 0
    rw [hfun] at h0
    refine h0.congr_deriv ?_
    change (Matrix.hillCompanionMatrix Ωsq t *ᵥ
      (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) t *ᵥ v)) 0 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol t 0, hcol t 1]
    simp [Matrix.hillCompanionMatrix_apply]
  · have h1 := (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hderiv t)
    change HasDerivAt (fun s ↦ (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) s *ᵥ v) 1)
      _ t at h1
    have hfun : (fun s ↦ (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) s *ᵥ v) 1) =
        fun s ↦ hillPrincipalMatrix Ωsq s 1 j := funext fun s ↦ hcol s 1
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    change (Matrix.hillCompanionMatrix Ωsq t *ᵥ
      (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix Ωsq) t *ᵥ v)) 1 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol t 0, hcol t 1]
    simp [Matrix.hillCompanionMatrix_apply]

/-- Derivative of `u₁` coincides with entry `M(t)₁₀`. -/
theorem hillPrincipalMatrix_one_zero_eq_deriv {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) (t : ℝ) :
    hillPrincipalMatrix Ωsq t 1 0 = deriv (hillPrincipalSol₁ Ωsq) t := by
  rw [funext (hillPrincipalSol₁_apply Ωsq)]
  exact ((hasDerivAt_hillCol hΩ 0).1 t).deriv.symm

/-- Derivative of `u₂` coincides with entry `M(t)₁₁`. -/
theorem hillPrincipalMatrix_one_one_eq_deriv {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) (t : ℝ) :
    hillPrincipalMatrix Ωsq t 1 1 = deriv (hillPrincipalSol₂ Ωsq) t := by
  rw [funext (hillPrincipalSol₂_apply Ωsq)]
  exact ((hasDerivAt_hillCol hΩ 1).1 t).deriv.symm

/-- Initial derivative `u₁'(0) = 0`. -/
theorem deriv_hillPrincipalSol₁_zero {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) :
    deriv (hillPrincipalSol₁ Ωsq) 0 = 0 := by
  rw [← hillPrincipalMatrix_one_zero_eq_deriv hΩ 0]; simp

/-- Initial derivative `u₂'(0) = 1`. -/
theorem deriv_hillPrincipalSol₂_zero {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) :
    deriv (hillPrincipalSol₂ Ωsq) 0 = 1 := by
  rw [← hillPrincipalMatrix_one_one_eq_deriv hΩ 0]; simp

/-- First principal function `hillPrincipalSol₁ Ωsq` solves Hill's equation. -/
theorem isHillSol_hillPrincipalSol₁ {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) :
    IsHillSol Ωsq (hillPrincipalSol₁ Ωsq) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_hillCol hΩ 0
  exact (isHillSol_iff _ _).mpr ⟨fun s ↦ hillPrincipalMatrix Ωsq s 1 0, h1, h2⟩

/-- Second principal function `hillPrincipalSol₂ Ωsq` solves Hill's equation. -/
theorem isHillSol_hillPrincipalSol₂ {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) :
    IsHillSol Ωsq (hillPrincipalSol₂ Ωsq) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_hillCol hΩ 1
  exact (isHillSol_iff _ _).mpr ⟨fun s ↦ hillPrincipalMatrix Ωsq s 1 1, h1, h2⟩

/-- Unimodularity `det M(T) = 1` of the Hill transfer matrix. -/
theorem det_hillPrincipalMatrix_eq_one {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) (T : ℝ) :
    (hillPrincipalMatrix Ωsq T).det = 1 := by
  rw [hillPrincipalMatrix_apply]
  exact TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (Matrix.continuous_hillCompanionMatrix hΩ)
    (by simp [Matrix.trace_hillCompanionMatrix])

private lemma hasDerivAt_state_of_isHillSol {Ωsq : ℝ → ℝ} {u : ℝ → ℝ} (hu : IsHillSol Ωsq u) :
    ∀ t, HasDerivAt (fun s ↦ ![u s, deriv u s])
      (Matrix.hillCompanionMatrix Ωsq t *ᵥ ![u t, deriv u t]) t := by
  obtain ⟨u', h1, h2⟩ := (isHillSol_iff Ωsq u).mp hu
  have hu' : u' = deriv u := funext fun s ↦ (h1 s).deriv.symm
  subst hu'
  let L : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (x y : ℝ) : L (x, y) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  intro t
  have hprod : HasDerivAt (fun s ↦ (u s, deriv u s)) (deriv u t, -(Ωsq t * u t)) t :=
    (h1 t).prodMk (h2 t)
  have hpair := L.hasFDerivAt.comp_hasDerivAt t hprod
  have hfun : (L ∘ fun s ↦ (u s, deriv u s)) = fun s ↦ ![u s, deriv u s] :=
    funext fun s ↦ hL (u s) (deriv u s)
  rw [hfun, hL] at hpair
  refine hpair.congr_deriv ?_
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply]

/-- Cycle transfer representation `u(t + n T) = c₀ u₁(t) + c₁ u₂(t)` with
`c = M(T)^n *ᵥ (u(0), u'(0))`. -/
theorem hillSol_cycle_transfer {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hper : Function.Periodic Ωsq T) {u : ℝ → ℝ} (hu : IsHillSol Ωsq u) (n : ℕ) (t : ℝ) :
    let c := hillPrincipalMatrix Ωsq T ^ n *ᵥ ![u 0, deriv u 0]
    u (t + (n : ℝ) * T) = c 0 * hillPrincipalSol₁ Ωsq t + c 1 * hillPrincipalSol₂ Ωsq t := by
  intro c
  set A := Matrix.hillCompanionMatrix Ωsq
  have hA : Continuous A := Matrix.continuous_hillCompanionMatrix hΩ
  have hAper : Function.Periodic A T := Matrix.periodic_hillCompanionMatrix hper
  have hx := TauCeti.eq_dysonSeriesLeft_mulVec hA (hasDerivAt_state_of_isHillSol hu)
    (t + (n : ℝ) * T)
  have hadd : TauCeti.dysonSeriesLeft A (t + (n : ℝ) * T) =
      TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeriesLeft A T ^ n := by
    have hmul : ∀ m : ℕ, TauCeti.dysonSeriesLeft A (t + (m : ℝ) * T) =
        TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeriesLeft A T ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show t + ((m + 1 : ℕ) : ℝ) * T = (t + (m : ℝ) * T) + T by push_cast; ring,
          TauCeti.dysonSeriesLeft_add_of_periodic hA hAper, ih, pow_succ, mul_assoc]
    exact hmul n
  have h0 := congrFun hx 0
  dsimp only [Matrix.cons_val_zero] at h0
  rw [hadd, ← Matrix.mulVec_mulVec] at h0
  change u (t + (n : ℝ) * T) = (TauCeti.dysonSeriesLeft A t *ᵥ c) 0 at h0
  rw [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [hillPrincipalSol₁_apply, hillPrincipalSol₂_apply, hillPrincipalMatrix_apply]
  ring

/-- Midpoint symmetry `u₁(T) = u₂'(T)` (`M(T)₀₀ = M(T)₁₁`) whenever `Ω²(T - t) = Ω²(t)`
on `[0, T]`. -/
theorem hillPrincipalMatrix_midpoint_symm {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hT : 0 ≤ T) (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t) :
    hillPrincipalMatrix Ωsq T 0 0 = hillPrincipalMatrix Ωsq T 1 1 := by
  obtain ⟨hu₁, hu₁'⟩ := hasDerivAt_hillCol hΩ 0
  obtain ⟨hu₂, hu₂'⟩ := hasDerivAt_hillCol hΩ 1
  let u₁ : ℝ → ℝ := fun s ↦ hillPrincipalMatrix Ωsq s 0 0
  let u₁' : ℝ → ℝ := fun s ↦ hillPrincipalMatrix Ωsq s 1 0
  let u₂ : ℝ → ℝ := fun s ↦ hillPrincipalMatrix Ωsq s 0 1
  let u₂' : ℝ → ℝ := fun s ↦ hillPrincipalMatrix Ωsq s 1 1
  let w : ℝ → ℝ := fun t ↦ -u₂ t * u₁' (T - t) - u₂' t * u₁ (T - t)
  have hw_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w 0 (Set.Icc 0 T) t := by
    intro t ht
    have hrev : HasDerivAt (fun s ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    have hc1 : HasDerivAt (fun s ↦ u₁' (T - s)) (-(Ωsq (T - t) * u₁ (T - t)) * (-1)) t :=
      (hu₁' (T - t)).comp t hrev
    have hc2 : HasDerivAt (fun s ↦ u₁ (T - s)) (u₁' (T - t) * (-1)) t :=
      (hu₁ (T - t)).comp t hrev
    have hterm1 := ((hu₂ t).neg).mul hc1
    have hterm2 := (hu₂' t).mul hc2
    refine (hterm1.sub hterm2).hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.neg_apply]; rw [hsymm t ht]; ring
  have hw_const : w T = w 0 := by
    by_cases h0T : 0 < T
    · have hcont : ContinuousOn w (Set.Icc 0 T) := fun t ht ↦
        (hw_deriv t ht).continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (f := w) (f' := fun _ ↦ (0 : ℝ)) h0T hcont
        fun t ht ↦ (hw_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hsub : w T - w 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr h0T.ne')
      exact sub_eq_zero.mp hsub
    · have : T = 0 := le_antisymm (not_lt.mp h0T) hT
      subst this; rfl
  have hw0 : w 0 = -u₁' T * 0 - 1 * u₁ T := by
    simp [w, u₁, u₁', u₂, u₂']
  have hwT : w T = -u₂ T * 0 - u₂' T * 1 := by
    simp [w, u₁, u₁', u₂, u₂']
  linarith

/-- Midpoint symmetry of the exact Jacobi Hill forcing on `[0, P(μ)/2]`. -/
theorem mixedDuffingHillForcing_midpoint_symm (A q μ : ℝ) :
    let Ωsq : ℝ → ℝ := fun τ ↦ A + 2 * q * mixedDuffingExactSol μ (2 * τ)
    ∀ τ ∈ Set.Icc 0 (mixedDuffingPeriod μ / 2), Ωsq (mixedDuffingPeriod μ / 2 - τ) = Ωsq τ := by
  intro Ωsq τ _
  dsimp [Ωsq]
  rw [show 2 * (mixedDuffingPeriod μ / 2 - τ) = mixedDuffingPeriod μ - 2 * τ by ring,
    mixedDuffingExactSol_midpoint_symm]

/-- Midpoint symmetry of the variational trial Hill forcing on `[0, π]`. -/
theorem quarticTrialHillForcing_midpoint_symm (A q ε : ℝ) :
    let Ωsq : ℝ → ℝ := fun τ ↦ A + 2 * q * quarticTrialProfile ε (2 * τ)
    ∀ τ ∈ Set.Icc 0 Real.pi, Ωsq (Real.pi - τ) = Ωsq τ := by
  intro Ωsq τ _
  dsimp [Ωsq]
  rw [show 2 * (Real.pi - τ) = 2 * Real.pi - 2 * τ by ring,
    quarticTrialProfile_two_pi_sub]

/-! ### 4. Symmetric Transfer Matrix, Eigenvalues, and Asymptotic Growth Rate -/

/-- Under midpoint symmetry, `M(T)₀₁ = (h² - 1) / g` whenever `g = M(T)₁₀ ≠ 0`. -/
theorem symmetricTransferMatrix_entry_zero_one {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hT : 0 ≤ T) (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t)
    (hg : hillPrincipalMatrix Ωsq T 1 0 ≠ 0) :
    hillPrincipalMatrix Ωsq T 0 1 =
      (hillPrincipalMatrix Ωsq T 0 0 ^ 2 - 1) / hillPrincipalMatrix Ωsq T 1 0 := by
  have hdet := det_hillPrincipalMatrix_eq_one hΩ T
  have hmid := hillPrincipalMatrix_midpoint_symm hΩ hT hsymm
  rw [Matrix.det_fin_two, ← hmid] at hdet
  field_simp [hg]; linarith

/-- Under midpoint symmetry, Hill's discriminant equals `2 * M(T)₀₀`. -/
theorem hillDiscriminant_eq_two_mul_of_midpoint_symm {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hT : 0 ≤ T) (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t) :
    TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Ωsq) T =
      2 * hillPrincipalMatrix Ωsq T 0 0 := by
  rw [TauCeti.hillDiscriminant_def, ← hillPrincipalMatrix_apply, Matrix.trace_fin_two,
    ← hillPrincipalMatrix_midpoint_symm hΩ hT hsymm]
  ring

/-- Elliptic stability for `|h| < 1` under midpoint symmetry: all global solutions are uniformly
bounded via `TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two`. -/
theorem floquet_stability_of_abs_lt_one {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic Ωsq T)
    (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t)
    (hh : |hillPrincipalMatrix Ωsq T 0 0| < 1) :
    ∃ C > 0, ∀ u : ℝ → ℝ, IsHillSol Ωsq u → ∀ t : ℝ,
      ‖![u t, deriv u t]‖ ≤ C * ‖![u 0, deriv u 0]‖ := by
  have hΔ : |TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Ωsq) T| < 2 := by
    rw [hillDiscriminant_eq_two_mul_of_midpoint_symm hΩ hT.le hsymm, abs_mul,
      abs_of_pos two_pos]
    linarith
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (Matrix.continuous_hillCompanionMatrix hΩ) hT
    (Matrix.periodic_hillCompanionMatrix hper)
    (by simp [Matrix.trace_hillCompanionMatrix]) hΔ
  exact ⟨C, hC_pos, fun u hu t ↦ hC _ (hasDerivAt_state_of_isHillSol hu) t⟩

/-- Symmetric transfer matrix eigenvalues `h ± √(h² - 1)` when `1 < |h|`, with product `1` and
dominant multiplier `|lamMax| > 1`. -/
theorem symmetricTransferMatrix_eigenvalues {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ}
    (hT : 0 ≤ T) (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t)
    (hh : 1 < |hillPrincipalMatrix Ωsq T 0 0|) :
    let M := hillPrincipalMatrix Ωsq T
    let h := M 0 0
    let lamMax := if 0 < h then h + √(h ^ 2 - 1) else h - √(h ^ 2 - 1)
    let lamMin := if 0 < h then h - √(h ^ 2 - 1) else h + √(h ^ 2 - 1)
    lamMax * lamMin = 1 ∧ 1 < |lamMax| ∧ |lamMin| < 1 ∧
      (∃ v₁ : Fin 2 → ℝ, v₁ ≠ 0 ∧ M *ᵥ v₁ = lamMax • v₁) ∧
      (∃ v₂ : Fin 2 → ℝ, v₂ ≠ 0 ∧ M *ᵥ v₂ = lamMin • v₂) := by
  intro M h lamMax lamMin
  have hA := Matrix.continuous_hillCompanionMatrix hΩ
  have htr : ∫ s in (0 : ℝ)..T, (Matrix.hillCompanionMatrix Ωsq s).trace = 0 := by
    simp [Matrix.trace_hillCompanionMatrix]
  have hΔeq : TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Ωsq) T = 2 * h :=
    hillDiscriminant_eq_two_mul_of_midpoint_symm hΩ hT hsymm
  have hΔ : 2 < |TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Ωsq) T| := by
    rw [hΔeq, abs_mul, abs_of_pos two_pos]; linarith
  have hsplit := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant hA htr hΔ
  dsimp only at hsplit
  have hsq : √(h ^ 2 - 1) ^ 2 = h ^ 2 - 1 := Real.sq_sqrt (by nlinarith [sq_abs h])
  have hsqrt_disc : √((2 * h) ^ 2 - 4) = 2 * √(h ^ 2 - 1) := by
    rw [show (2 * h) ^ 2 - 4 = 2 ^ 2 * (h ^ 2 - 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hprod : lamMax * lamMin = 1 := by
    dsimp [lamMax, lamMin]; split_ifs <;> nlinarith [hsq]
  have hplus_eq : (2 * h + √((2 * h) ^ 2 - 4)) / 2 = h + √(h ^ 2 - 1) := by
    rw [hsqrt_disc]; ring
  have hminus_eq : (2 * h - √((2 * h) ^ 2 - 4)) / 2 = h - √(h ^ 2 - 1) := by
    rw [hsqrt_disc]; ring
  rw [hΔeq, hplus_eq, hminus_eq, ← hillPrincipalMatrix_apply] at hsplit
  rcases lt_abs.mp hh with hpos | hneg
  · have h0 : 0 < h := by linarith
    have hgt2 : 2 < 2 * h := by linarith
    have hdom := hsplit.2.2.2.1 hgt2
    simp only [lamMax, lamMin, h0, ↓reduceIte] at hprod ⊢
    exact ⟨hprod, hdom.1, hdom.2, hsplit.2.1, hsplit.2.2.1⟩
  · have hnot0 : ¬ 0 < h := by linarith
    have hltneg2 : 2 * h < -2 := by linarith
    have hdom := hsplit.2.2.2.2 hltneg2
    simp only [lamMax, lamMin, hnot0, ↓reduceIte] at hprod ⊢
    exact ⟨hprod, hdom.1, hdom.2, hsplit.2.2.1, hsplit.2.1⟩

/-- Asymptotic exponential growth rate `log |λ_max| / T` of multi-cycle Floquet iterates
`M^N *ᵥ (a v₁ + b v₂)` for any nonzero leading component `a ≠ 0` when `1 < |h|`. -/
theorem floquet_asymptotic_growth_rate {Ωsq : ℝ → ℝ} (hΩ : Continuous Ωsq) {T : ℝ} (hT : 0 < T)
    (hsymm : ∀ t ∈ Set.Icc 0 T, Ωsq (T - t) = Ωsq t)
    (hh : 1 < |hillPrincipalMatrix Ωsq T 0 0|)
    {v₁ v₂ : Fin 2 → ℝ} (hv₁_ne : v₁ ≠ 0)
    (hv₁ : hillPrincipalMatrix Ωsq T *ᵥ v₁ =
      (if 0 < hillPrincipalMatrix Ωsq T 0 0
        then hillPrincipalMatrix Ωsq T 0 0 + √(hillPrincipalMatrix Ωsq T 0 0 ^ 2 - 1)
        else hillPrincipalMatrix Ωsq T 0 0 - √(hillPrincipalMatrix Ωsq T 0 0 ^ 2 - 1)) • v₁)
    (hv₂ : hillPrincipalMatrix Ωsq T *ᵥ v₂ =
      (if 0 < hillPrincipalMatrix Ωsq T 0 0
        then hillPrincipalMatrix Ωsq T 0 0 - √(hillPrincipalMatrix Ωsq T 0 0 ^ 2 - 1)
        else hillPrincipalMatrix Ωsq T 0 0 + √(hillPrincipalMatrix Ωsq T 0 0 ^ 2 - 1)) • v₂)
    {a b : ℝ} (ha : a ≠ 0) :
    let M := hillPrincipalMatrix Ωsq T
    let h := M 0 0
    let lamMax := if 0 < h then h + √(h ^ 2 - 1) else h - √(h ^ 2 - 1)
    Filter.Tendsto
      (fun N : ℕ ↦ Real.log ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ / ((N : ℝ) * T))
      Filter.atTop (𝓝 (Real.log |lamMax| / T)) := by
  intro M h lamMax
  set lamMin := if 0 < h then h - √(h ^ 2 - 1) else h + √(h ^ 2 - 1)
  change M *ᵥ v₁ = lamMax • v₁ at hv₁
  change M *ᵥ v₂ = lamMin • v₂ at hv₂
  obtain ⟨hprod, hlamMax, hlamMin, _, _⟩ :=
    symmetricTransferMatrix_eigenvalues hΩ hT.le hsymm hh
  have hpow₁ (N : ℕ) : M ^ N *ᵥ v₁ = (lamMax ^ N) • v₁ := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv₁, smul_smul, pow_succ]
  have hpow₂ (N : ℕ) : M ^ N *ᵥ v₂ = (lamMin ^ N) • v₂ := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv₂, smul_smul, pow_succ]
  have hvec (N : ℕ) :
      M ^ N *ᵥ (a • v₁ + b • v₂) = (a * lamMax ^ N) • v₁ + (b * lamMin ^ N) • v₂ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpow₁, hpow₂,
      smul_smul, smul_smul]
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hlamMax_pos : 0 < |lamMax| := zero_lt_one.trans hlamMax
  have hlamMax_ne : lamMax ≠ 0 := abs_pos.mp hlamMax_pos
  have hratio_abs : |lamMin / lamMax| < 1 := by
    rw [abs_div, div_lt_one hlamMax_pos]; exact hlamMin.trans hlamMax
  have hratio_tend : Tendsto (fun N : ℕ ↦ |lamMin / lamMax| ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hratio_abs
  have hrem_tend : Tendsto (fun N : ℕ ↦ (|b| * ‖v₂‖ / (|a| * ‖v₁‖)) * |lamMin / lamMax| ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hratio_tend
  let r : ℕ → ℝ := fun N ↦ (|b| * ‖v₂‖ / (|a| * ‖v₁‖)) * |lamMin / lamMax| ^ N
  have hr_nonneg (N : ℕ) : 0 ≤ r N := by
    dsimp [r]; positivity
  have hnorm_bounds (N : ℕ) :
      |a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N) ≤ ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ ∧
      ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ ≤ |a| * ‖v₁‖ * |lamMax| ^ N * (1 + r N) := by
    rw [hvec N]
    have hnorm₁ : ‖(a * lamMax ^ N) • v₁‖ = |a| * ‖v₁‖ * |lamMax| ^ N := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]; ring
    have hnorm₂ : ‖(b * lamMin ^ N) • v₂‖ = |a| * ‖v₁‖ * |lamMax| ^ N * r N := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      dsimp [r]
      rw [abs_div, div_pow]
      field_simp [ha_pos.ne', hv₁_pos.ne', hlamMax_pos.ne']
    have hle : ‖(a * lamMax ^ N) • v₁ + (b * lamMin ^ N) • v₂‖ ≤
        |a| * ‖v₁‖ * |lamMax| ^ N * (1 + r N) :=
      (norm_add_le _ _).trans_eq (by rw [hnorm₁, hnorm₂]; ring)
    have hge : |a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N) ≤
        ‖(a * lamMax ^ N) • v₁ + (b * lamMin ^ N) • v₂‖ := by
      have htri := norm_sub_le_norm_add ((a * lamMax ^ N) • v₁) ((b * lamMin ^ N) • v₂)
      linarith [hnorm₁, hnorm₂, htri]
    exact ⟨hge, hle⟩
  have hlo_ev : ∀ᶠ N in atTop, 0 < 1 - r N := by
    have hlt : ∀ᶠ N in atTop, r N < 1 / 2 :=
      hrem_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact hlt.mono fun N hN ↦ by linarith
  have hlo_log :
      ∀ᶠ N : ℕ in atTop,
        Real.log (|a| * ‖v₁‖ * (1 - r N)) / ((N : ℝ) * T) + Real.log |lamMax| / T ≤
          Real.log ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ / ((N : ℝ) * T) := by
    filter_upwards [hlo_ev, eventually_gt_atTop (0 : ℕ)] with N h1r hN
    have hpos_lo : 0 < |a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N) := by positivity
    have hpos_norm : 0 < ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ :=
      hpos_lo.trans_le (hnorm_bounds N).1
    have hlog := (Real.log_le_log_iff hpos_lo hpos_norm).mpr (hnorm_bounds N).1
    have hsplit_log : Real.log (|a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N)) =
        Real.log (|a| * ‖v₁‖ * (1 - r N)) + (N : ℝ) * Real.log |lamMax| := by
      rw [show |a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N) =
          (|a| * ‖v₁‖ * (1 - r N)) * |lamMax| ^ N by ring,
        Real.log_mul (by positivity) (pow_ne_zero N hlamMax_pos.ne'), Real.log_pow]
    have hNT : (0 : ℝ) < (N : ℝ) * T := mul_pos (Nat.cast_pos.mpr hN) hT
    rw [hsplit_log] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hNT.le
    rw [add_div, show (N : ℝ) * Real.log |lamMax| / ((N : ℝ) * T) = Real.log |lamMax| / T by
      field_simp [(Nat.cast_pos.mpr hN).ne', hT.ne']] at hdiv
    exact hdiv
  have hhi_log :
      ∀ᶠ N : ℕ in atTop,
        Real.log ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ / ((N : ℝ) * T) ≤
          Real.log (|a| * ‖v₁‖ * (1 + r N)) / ((N : ℝ) * T) + Real.log |lamMax| / T := by
    filter_upwards [hlo_ev, eventually_gt_atTop (0 : ℕ)] with N h1r hN
    have hpos_lo : 0 < |a| * ‖v₁‖ * |lamMax| ^ N * (1 - r N) := by positivity
    have hpos_norm : 0 < ‖M ^ N *ᵥ (a • v₁ + b • v₂)‖ :=
      hpos_lo.trans_le (hnorm_bounds N).1
    have hpos_hi : 0 < |a| * ‖v₁‖ * |lamMax| ^ N * (1 + r N) := by
      have := hr_nonneg N; positivity
    have hlog := (Real.log_le_log_iff hpos_norm hpos_hi).mpr (hnorm_bounds N).2
    have hsplit_log : Real.log (|a| * ‖v₁‖ * |lamMax| ^ N * (1 + r N)) =
        Real.log (|a| * ‖v₁‖ * (1 + r N)) + (N : ℝ) * Real.log |lamMax| := by
      rw [show |a| * ‖v₁‖ * |lamMax| ^ N * (1 + r N) =
          (|a| * ‖v₁‖ * (1 + r N)) * |lamMax| ^ N by ring,
        Real.log_mul (by positivity) (pow_ne_zero N hlamMax_pos.ne'), Real.log_pow]
    have hNT : (0 : ℝ) < (N : ℝ) * T := mul_pos (Nat.cast_pos.mpr hN) hT
    rw [hsplit_log] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hNT.le
    rw [add_div, show (N : ℝ) * Real.log |lamMax| / ((N : ℝ) * T) = Real.log |lamMax| / T by
      field_simp [(Nat.cast_pos.mpr hN).ne', hT.ne']] at hdiv
    exact hdiv
  have hden_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) * T) atTop atTop :=
    (tendsto_natCast_atTop_atTop).atTop_mul_const hT
  have hconst_pos : |a| * ‖v₁‖ ≠ 0 := (mul_pos ha_pos hv₁_pos).ne'
  have hlim_lo :
      Tendsto (fun N : ℕ ↦ Real.log (|a| * ‖v₁‖ * (1 - r N)) / ((N : ℝ) * T) +
        Real.log |lamMax| / T) atTop (𝓝 (Real.log |lamMax| / T)) := by
    have harg_lo : Tendsto (fun N : ℕ ↦ |a| * ‖v₁‖ * (1 - r N)) atTop (𝓝 (|a| * ‖v₁‖)) := by
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := |a| * ‖v₁‖)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hrem_tend)
    have hnum : Tendsto (fun N : ℕ ↦ Real.log (|a| * ‖v₁‖ * (1 - r N))) atTop
        (𝓝 (Real.log (|a| * ‖v₁‖))) :=
      Filter.Tendsto.log harg_lo hconst_pos
    simpa using (hnum.div_atTop hden_tend).add tendsto_const_nhds
  have hlim_hi :
      Tendsto (fun N : ℕ ↦ Real.log (|a| * ‖v₁‖ * (1 + r N)) / ((N : ℝ) * T) +
        Real.log |lamMax| / T) atTop (𝓝 (Real.log |lamMax| / T)) := by
    have harg_hi : Tendsto (fun N : ℕ ↦ |a| * ‖v₁‖ * (1 + r N)) atTop (𝓝 (|a| * ‖v₁‖)) := by
      simpa only [add_zero, mul_one] using
        (tendsto_const_nhds (x := |a| * ‖v₁‖)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add hrem_tend)
    have hnum : Tendsto (fun N : ℕ ↦ Real.log (|a| * ‖v₁‖ * (1 + r N))) atTop
        (𝓝 (Real.log (|a| * ‖v₁‖))) :=
      Filter.Tendsto.log harg_hi hconst_pos
    simpa using (hnum.div_atTop hden_tend).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo_log hhi_log

end Papers.arxiv_2401_13083
