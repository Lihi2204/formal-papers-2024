module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leia Barrowes, Fred C. Adams, Anthony M.
   Bloch, John T. Giblin,, Scott Watson, "Generalized Models for Inflationary Preheating:
   Oscillations and Symmetries", arXiv:2401.13083 (v1), https://arxiv.org/abs/2401.13083, DOI:
   https://doi.org/10.1103/PhysRevD.110.123511. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Nonlinear Inflaton Oscillations in Quartic and Mixed Potentials

Formalizes the background inflaton oscillator theory from Barrowes–Adams–Bloch–Giblin–Watson
(`arXiv:2401.13083v1`): scaling reduction (`φ'' + m² φ + λ φ³ = 0` and `m = 0`), conserved
energy and invariant strip, exact Jacobi solution `cn(√(1 + μ²) t, k)` with
`ODE_solution_unique_univ` uniqueness, period, midpoint symmetry, AGM enclosure
`0.84720 < ω̃ < 0.84723`, quadrature substitution, leading-order Padé frequency, variational
trial action, and unique minimizer `0.1703 < ε_* < 0.1705`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13083

open Real Filter Set MeasureTheory intervalIntegral
open scoped NNReal

/-! ### 1. Duffing ODEs and Scaling Reduction -/

/-- Global solution predicate for `φ'' + m² φ + λ φ³ = 0` with `φ(0) = amp`, `φ'(0) = 0`. -/
def IsMixedDuffingSol (m lam amp : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) ∧
    (∀ t, HasDerivAt φ' (-(m ^ 2 * φ t + lam * φ t ^ 3)) t) ∧ φ 0 = amp ∧ φ' 0 = 0

/-- Definitional equality for `IsMixedDuffingSol`. -/
theorem isMixedDuffingSol_def (m lam amp : ℝ) (φ : ℝ → ℝ) :
    IsMixedDuffingSol m lam amp φ =
      (∃ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) ∧
        (∀ t, HasDerivAt φ' (-(m ^ 2 * φ t + lam * φ t ^ 3)) t) ∧ φ 0 = amp ∧ φ' 0 = 0) := (rfl)

/-- Characterization of `IsMixedDuffingSol`. -/
@[simp]
theorem isMixedDuffingSol_iff (m lam amp : ℝ) (φ : ℝ → ℝ) :
    IsMixedDuffingSol m lam amp φ ↔
      ∃ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) ∧
        (∀ t, HasDerivAt φ' (-(m ^ 2 * φ t + lam * φ t ^ 3)) t) ∧ φ 0 = amp ∧ φ' 0 = 0 := Iff.rfl

/-- Global solution predicate for `φR'' + μ² φR + φR³ = 0` with `φR(0) = 1`, `φR'(0) = 0`. -/
def IsReducedDuffingSol (μ : ℝ) (φR : ℝ → ℝ) : Prop :=
  ∃ φR' : ℝ → ℝ, (∀ t, HasDerivAt φR (φR' t) t) ∧
    (∀ t, HasDerivAt φR' (-(μ ^ 2 * φR t + φR t ^ 3)) t) ∧ φR 0 = 1 ∧ φR' 0 = 0

/-- Definitional equality for `IsReducedDuffingSol`. -/
theorem isReducedDuffingSol_def (μ : ℝ) (φR : ℝ → ℝ) :
    IsReducedDuffingSol μ φR =
      (∃ φR' : ℝ → ℝ, (∀ t, HasDerivAt φR (φR' t) t) ∧
        (∀ t, HasDerivAt φR' (-(μ ^ 2 * φR t + φR t ^ 3)) t) ∧ φR 0 = 1 ∧ φR' 0 = 0) := (rfl)

/-- Characterization of `IsReducedDuffingSol`. -/
@[simp]
theorem isReducedDuffingSol_iff (μ : ℝ) (φR : ℝ → ℝ) :
    IsReducedDuffingSol μ φR ↔
      ∃ φR' : ℝ → ℝ, (∀ t, HasDerivAt φR (φR' t) t) ∧
        (∀ t, HasDerivAt φR' (-(μ ^ 2 * φR t + φR t ^ 3)) t) ∧ φR 0 = 1 ∧ φR' 0 = 0 := Iff.rfl

/-- `IsReducedDuffingSol μ` is `IsMixedDuffingSol μ 1 1`. -/
theorem isReducedDuffingSol_eq_isMixedDuffingSol (μ : ℝ) (φR : ℝ → ℝ) :
    IsReducedDuffingSol μ φR = IsMixedDuffingSol μ 1 1 φR := by
  simp [IsReducedDuffingSol, IsMixedDuffingSol]

/-- Scaling equivalence reducing `φ(t) = amp * φR(√lam * amp * t)` to `μ = m / (√lam * amp)`. -/
theorem isMixedDuffingSol_rescaled_iff {m lam amp : ℝ} (hlam : 0 < lam) (hamp : 0 < amp)
    (φR : ℝ → ℝ) :
    IsMixedDuffingSol m lam amp (fun t ↦ amp * φR (√lam * amp * t)) ↔
      IsReducedDuffingSol (m / (√lam * amp)) φR := by
  set c : ℝ := √lam * amp
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hlam) hamp
  have hc2 : c ^ 2 = lam * amp ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  rw [isMixedDuffingSol_iff, isReducedDuffingSol_iff]
  refine ⟨fun ⟨φ', hφ, hφ', h0, h'0⟩ ↦ ⟨fun s ↦ φ' (s / c) / (amp * c), fun s ↦ ?_,
      fun s ↦ ?_, mul_left_cancel₀ hamp.ne' (by simpa [mul_zero] using h0),
      by simp [zero_div, h'0]⟩,
    fun ⟨φR', hφR, hφR', h0, h'0⟩ ↦ ⟨fun t ↦ amp * c * φR' (c * t), fun t ↦ ?_,
      fun t ↦ ?_, by simp [mul_zero, h0], by simp [mul_zero, h'0]⟩⟩
  · have hs : HasDerivAt (fun x ↦ amp⁻¹ * (amp * φR (c * (x / c))))
        (amp⁻¹ * (φ' (s / c) * c⁻¹)) s := by
      simpa [Function.comp_def] using
        ((hφ (s / c)).comp s ((hasDerivAt_id s).div_const c)).const_mul amp⁻¹
    rw [show (fun x ↦ amp⁻¹ * (amp * φR (c * (x / c)))) = φR by
      ext x; field_simp [hamp.ne', hc.ne']] at hs
    exact hs.congr_deriv (by field_simp [hamp.ne', hc.ne'])
  · refine (((hφ' (s / c)).comp s ((hasDerivAt_id s).div_const c)).div_const
        (amp * c)).congr_deriv ?_
    rw [mul_div_cancel₀ s hc.ne']; field_simp [hamp.ne', hc.ne']; rw [hc2]; ring
  · exact (((hφR (c * t)).comp t ((hasDerivAt_id t).const_mul c)).const_mul amp).congr_deriv
      (by simp [mul_assoc, mul_comm])
  · refine (((hφR' (c * t)).comp t ((hasDerivAt_id t).const_mul c)).const_mul
        (amp * c)).congr_deriv ?_
    simp only [mul_one]; field_simp [hc.ne']; rw [hc2]; ring

/-- Pure quartic specialization (`m = 0`) of the scaling reduction. -/
theorem isQuarticInflatonSol_rescaled_iff {lam amp : ℝ} (hlam : 0 < lam) (hamp : 0 < amp)
    (φR : ℝ → ℝ) :
    IsMixedDuffingSol 0 lam amp (fun t ↦ amp * φR (√lam * amp * t)) ↔
      IsReducedDuffingSol 0 φR := by
  simpa using isMixedDuffingSol_rescaled_iff (m := 0) hlam hamp φR

/-! ### 2. Energy Conservation and Boundedness -/

/-- Reduced Duffing energy functional `v² / 2 + μ² x² / 2 + x⁴ / 4`. -/
def reducedDuffingEnergy (μ : ℝ) (φR φR' : ℝ → ℝ) (t : ℝ) : ℝ :=
  φR' t ^ 2 / 2 + μ ^ 2 * φR t ^ 2 / 2 + φR t ^ 4 / 4

/-- Definitional equality for `reducedDuffingEnergy`. -/
theorem reducedDuffingEnergy_def (μ : ℝ) (φR φR' : ℝ → ℝ) (t : ℝ) :
    reducedDuffingEnergy μ φR φR' t =
      φR' t ^ 2 / 2 + μ ^ 2 * φR t ^ 2 / 2 + φR t ^ 4 / 4 := (rfl)

/-- Evaluation lemma for `reducedDuffingEnergy`. -/
@[simp]
theorem reducedDuffingEnergy_apply (μ : ℝ) (φR φR' : ℝ → ℝ) (t : ℝ) :
    reducedDuffingEnergy μ φR φR' t =
      φR' t ^ 2 / 2 + μ ^ 2 * φR t ^ 2 / 2 + φR t ^ 4 / 4 := (rfl)

/-- Along any solution pair `(φR, φR')` of the reduced Duffing ODE, energy has zero derivative. -/
theorem hasDerivAt_reducedDuffingEnergy {μ : ℝ} {φR φR' : ℝ → ℝ} {t : ℝ}
    (h1 : HasDerivAt φR (φR' t) t) (h2 : HasDerivAt φR' (-(μ ^ 2 * φR t + φR t ^ 3)) t) :
    HasDerivAt (reducedDuffingEnergy μ φR φR') 0 t := by
  have hd := (((h2.pow 2).div_const 2).add (((h1.pow 2).const_mul (μ ^ 2)).div_const 2)).add
    ((h1.pow 4).div_const 4)
  rw [funext (reducedDuffingEnergy_apply μ φR φR')]; exact hd.congr_deriv (by ring)

private lemma deriv_eq_witness_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) :
    ∃ φR' : ℝ → ℝ, φR' = deriv φR ∧ (∀ t, HasDerivAt φR (φR' t) t) ∧
      (∀ t, HasDerivAt φR' (-(μ ^ 2 * φR t + φR t ^ 3)) t) ∧ φR 0 = 1 ∧ φR' 0 = 0 := by
  obtain ⟨φR', h1, h2, h0, h'0⟩ := (isReducedDuffingSol_iff μ φR).mp h
  exact ⟨φR', funext fun t ↦ (h1 t).deriv.symm, h1, h2, h0, h'0⟩

/-- Conserved energy `reducedDuffingEnergy μ φR (deriv φR) t = μ² / 2 + 1 / 4`. -/
theorem reducedDuffingEnergy_eq_const_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) (t : ℝ) :
    reducedDuffingEnergy μ φR (deriv φR) t = μ ^ 2 / 2 + 1 / 4 := by
  obtain ⟨φR', rfl, h1, h2, h0, h'0⟩ := deriv_eq_witness_of_isReducedDuffingSol h
  rw [is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_reducedDuffingEnergy (h1 s) (h2 s)).differentiableAt)
    (fun s ↦ (hasDerivAt_reducedDuffingEnergy (h1 s) (h2 s)).deriv) t 0,
    reducedDuffingEnergy_apply, h0, h'0]; ring

/-- Algebraic first integral relating `(φR' t)²` and `φR t` along any reduced Duffing solution. -/
theorem deriv_sq_eq_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) (t : ℝ) :
    deriv φR t ^ 2 = (1 - φR t ^ 2) * (μ ^ 2 + 1 / 2 + φR t ^ 2 / 2) := by
  have he := reducedDuffingEnergy_eq_const_of_isReducedDuffingSol h t
  rw [reducedDuffingEnergy_apply] at he; linarith

/-- Global amplitude bound `|φR t| ≤ 1` for every reduced Duffing solution. -/
theorem abs_le_one_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) (t : ℝ) : |φR t| ≤ 1 := by
  have hsq := deriv_sq_eq_of_isReducedDuffingSol h t
  have hnonneg : 0 ≤ 1 - φR t ^ 2 := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hlt (by positivity : 0 < μ ^ 2 + 1 / 2 + φR t ^ 2 / 2),
      sq_nonneg (deriv φR t)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Global velocity bound `|φR' t| ≤ √(μ² + 1)` on the invariant strip. -/
theorem abs_deriv_le_sqrt_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) (t : ℝ) : |deriv φR t| ≤ √(μ ^ 2 + 1) := by
  have hsq := deriv_sq_eq_of_isReducedDuffingSol h t
  have hφ2 : φR t ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le_one_of_isReducedDuffingSol h t)
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (φR t)])

/-! ### 3. Exact Jacobi Elliptic Solution, Period, and AGM Representation -/

/-- Elliptic modulus `k = (√(2 (1 + μ²)))⁻¹` for the reduced mixed Duffing oscillator. -/
def mixedEllipticModulus (μ : ℝ) : ℝ := (√(2 * (1 + μ ^ 2)))⁻¹

/-- Definitional equality for `mixedEllipticModulus`. -/
theorem mixedEllipticModulus_def (μ : ℝ) : mixedEllipticModulus μ = (√(2 * (1 + μ ^ 2)))⁻¹ :=
  (rfl)

/-- Square of the elliptic modulus: `k² = (2 (1 + μ²))⁻¹`. -/
theorem mixedEllipticModulus_sq (μ : ℝ) :
    mixedEllipticModulus μ ^ 2 = (2 * (1 + μ ^ 2))⁻¹ := by
  rw [mixedEllipticModulus_def, inv_pow, Real.sq_sqrt (by positivity)]

/-- Positivity of the elliptic modulus `mixedEllipticModulus μ`. -/
theorem mixedEllipticModulus_pos (μ : ℝ) : 0 < mixedEllipticModulus μ := by
  rw [mixedEllipticModulus_def]; positivity

/-- Upper bound `mixedEllipticModulus μ ^ 2 ≤ 1 / 2`. -/
theorem mixedEllipticModulus_sq_le_half (μ : ℝ) : mixedEllipticModulus μ ^ 2 ≤ 1 / 2 := by
  rw [mixedEllipticModulus_sq, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith [sq_nonneg μ])

/-- Strict modulus bound `mixedEllipticModulus μ ^ 2 < 1`. -/
theorem mixedEllipticModulus_sq_lt_one (μ : ℝ) : mixedEllipticModulus μ ^ 2 < 1 :=
  (mixedEllipticModulus_sq_le_half μ).trans_lt (by norm_num)

/-- Exact Jacobi cosine solution `φR(t) = cn(√(1 + μ²) t, k)` of the reduced mixed Duffing ODE. -/
def mixedDuffingExactSol (μ t : ℝ) : ℝ :=
  TauCeti.Real.jacobiCn (mixedEllipticModulus μ) (√(1 + μ ^ 2) * t)

/-- Definitional equality for `mixedDuffingExactSol`. -/
theorem mixedDuffingExactSol_def (μ t : ℝ) :
    mixedDuffingExactSol μ t =
      TauCeti.Real.jacobiCn (mixedEllipticModulus μ) (√(1 + μ ^ 2) * t) := (rfl)

/-- Evaluation lemma for `mixedDuffingExactSol`. -/
@[simp]
theorem mixedDuffingExactSol_apply (μ t : ℝ) :
    mixedDuffingExactSol μ t =
      TauCeti.Real.jacobiCn (mixedEllipticModulus μ) (√(1 + μ ^ 2) * t) := (rfl)

/-- Initial value `mixedDuffingExactSol μ 0 = 1`. -/
theorem mixedDuffingExactSol_zero (μ : ℝ) : mixedDuffingExactSol μ 0 = 1 := by simp

/-- Verification that `mixedDuffingExactSol μ` solves the reduced Duffing equation. -/
theorem isReducedDuffingSol_mixedDuffingExactSol (μ : ℝ) :
    IsReducedDuffingSol μ (mixedDuffingExactSol μ) := by
  set k : ℝ := mixedEllipticModulus μ
  set α : ℝ := √(1 + μ ^ 2)
  have hk : k ^ 2 < 1 := mixedEllipticModulus_sq_lt_one μ
  have hα2 : α ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hk2 : 2 * k ^ 2 * α ^ 2 = 1 := by
    rw [mixedEllipticModulus_sq, hα2]; field_simp [show (0 : ℝ) < 1 + μ ^ 2 by positivity]
  rw [isReducedDuffingSol_iff]
  refine ⟨fun t ↦ -α * TauCeti.Real.jacobiSn k (α * t) * TauCeti.Real.jacobiDn k (α * t),
    fun t ↦ ?_, fun t ↦ ?_, by simp, by simp⟩
  · have hu : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    exact ((TauCeti.Real.hasDerivAt_jacobiCn hk (α * t)).comp t hu).congr_deriv (by ring)
  · have hu : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    have hprod := (((TauCeti.Real.hasDerivAt_jacobiSn hk (α * t)).comp t hu).const_mul (-α)).mul
      ((TauCeti.Real.hasDerivAt_jacobiDn hk (α * t)).comp t hu)
    refine hprod.congr_deriv ?_
    dsimp only [Function.comp_def]; simp only [mixedDuffingExactSol_apply]
    set cn := TauCeti.Real.jacobiCn k (α * t); set sn := TauCeti.Real.jacobiSn k (α * t)
    set dn := TauCeti.Real.jacobiDn k (α * t)
    calc
      -α * (cn * dn * α) * dn + -α * sn * (-k ^ 2 * sn * cn * α)
          = -(α ^ 2 * cn * (dn ^ 2 - k ^ 2 * sn ^ 2)) := by ring
      _ = -(α ^ 2 * cn) + (2 * k ^ 2 * α ^ 2) * cn * (1 - cn ^ 2) := by
          rw [TauCeti.Real.jacobiDn_sq hk.le (α * t),
            eq_sub_of_add_eq (TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (α * t))]; ring
      _ = -(μ ^ 2 * cn + cn ^ 3) := by rw [hk2, hα2]; ring

/-- Global uniqueness of `mixedDuffingExactSol μ` via `ODE_solution_unique_univ` on
`|x| ≤ 1, |v| ≤ √(μ² + 1)`. -/
theorem eq_mixedDuffingExactSol_of_isReducedDuffingSol {μ : ℝ} {φR : ℝ → ℝ}
    (h : IsReducedDuffingSol μ φR) : φR = mixedDuffingExactSol μ := by
  obtain ⟨φR', hφR'_eq, hφ1, hφ2, hφ0, hφ'0⟩ := deriv_eq_witness_of_isReducedDuffingSol h
  obtain ⟨ψ', hψ'_eq, hψ1, hψ2, hψ0, hψ'0⟩ :=
    deriv_eq_witness_of_isReducedDuffingSol (isReducedDuffingSol_mixedDuffingExactSol μ)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (p.2, -(μ ^ 2 * p.1 + p.1 ^ 3))
  let S : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ √(μ ^ 2 + 1)}
  let K : ℝ≥0 := ⟨μ ^ 2 + 4, by positivity⟩
  have hv : ∀ t, LipschitzOnWith K (v t) S := fun _ ↦
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
      rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
      have hK1 : (1 : ℝ) ≤ K := by change 1 ≤ μ ^ 2 + 4; nlinarith [sq_nonneg μ]
      have hpoly : |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2| ≤ 3 := by
        have h1 := (abs_add_le (p.1 ^ 2 + p.1 * q.1) (q.1 ^ 2)).trans
          (add_le_add (abs_add_le (p.1 ^ 2) (p.1 * q.1)) le_rfl)
        rw [abs_mul, abs_pow, abs_pow] at h1
        nlinarith [hp.1, hq.1, abs_nonneg p.1, abs_nonneg q.1]
      have hfac : -(μ ^ 2 * p.1 + p.1 ^ 3) - -(μ ^ 2 * q.1 + q.1 ^ 3) =
          -(μ ^ 2 + (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2)) * (p.1 - q.1) := by ring
      have h2 : |μ ^ 2 + (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2)| ≤ K :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg μ)]; change _ ≤ μ ^ 2 + 4; linarith)
      refine ⟨(le_max_right |p.1 - q.1| |p.2 - q.2|).trans
          (le_mul_of_one_le_left (le_max_iff.mpr (Or.inl (abs_nonneg _))) hK1), ?_⟩
      change |-(μ ^ 2 * p.1 + p.1 ^ 3) - -(μ ^ 2 * q.1 + q.1 ^ 3)| ≤
        (K : ℝ) * max |p.1 - q.1| |p.2 - q.2|
      rw [hfac, abs_mul, abs_neg]
      exact mul_le_mul h2 (le_max_left _ _) (abs_nonneg _) (by positivity)
  have hsol_φ : ∀ t, HasDerivAt (fun s ↦ (φR s, φR' s)) (v t (φR t, φR' t)) t ∧
      (φR t, φR' t) ∈ S := fun t ↦ ⟨(hφ1 t).prodMk (hφ2 t),
    abs_le_one_of_isReducedDuffingSol h t, hφR'_eq ▸ abs_deriv_le_sqrt_of_isReducedDuffingSol h t⟩
  have hsol_ψ : ∀ t, HasDerivAt (fun s ↦ (mixedDuffingExactSol μ s, ψ' s))
      (v t (mixedDuffingExactSol μ t, ψ' t)) t ∧ (mixedDuffingExactSol μ t, ψ' t) ∈ S :=
    fun t ↦ ⟨(hψ1 t).prodMk (hψ2 t),
      abs_le_one_of_isReducedDuffingSol (isReducedDuffingSol_mixedDuffingExactSol μ) t,
      hψ'_eq ▸ abs_deriv_le_sqrt_of_isReducedDuffingSol
        (isReducedDuffingSol_mixedDuffingExactSol μ) t⟩
  exact funext fun t ↦ congrArg Prod.fst (congrFun
    (ODE_solution_unique_univ hv hsol_φ hsol_ψ (t₀ := 0) (by simp [hφ0, hφ'0, hψ'0])) t)

/-- Oscillation period `P(μ) = 4 √2 k K(k)` of the reduced mixed Duffing oscillator. -/
def mixedDuffingPeriod (μ : ℝ) : ℝ :=
  4 * √2 * mixedEllipticModulus μ * TauCeti.Real.legendreK (mixedEllipticModulus μ)

/-- Definitional equality for `mixedDuffingPeriod`. -/
theorem mixedDuffingPeriod_def (μ : ℝ) :
    mixedDuffingPeriod μ =
      4 * √2 * mixedEllipticModulus μ * TauCeti.Real.legendreK (mixedEllipticModulus μ) := (rfl)

/-- Positivity of `mixedDuffingPeriod μ`. -/
theorem mixedDuffingPeriod_pos (μ : ℝ) : 0 < mixedDuffingPeriod μ := by
  rw [mixedDuffingPeriod_def]
  exact mul_pos (mul_pos (by positivity) (mixedEllipticModulus_pos μ))
    (TauCeti.Real.legendreK_pos (mixedEllipticModulus_sq_lt_one μ))

/-- Equivalent form `mixedDuffingPeriod μ = 4 K(k) / √(1 + μ²)`. -/
theorem mixedDuffingPeriod_eq_four_div_sqrt (μ : ℝ) :
    mixedDuffingPeriod μ =
      4 * TauCeti.Real.legendreK (mixedEllipticModulus μ) / √(1 + μ ^ 2) := by
  rw [mixedDuffingPeriod_def, mixedEllipticModulus_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + μ ^ 2)).ne']

/-- AGM form of the reduced mixed Duffing period. -/
theorem mixedDuffingPeriod_eq_agm (μ : ℝ) :
    mixedDuffingPeriod μ = 2 * Real.pi /
      (√(1 + μ ^ 2) * (NNReal.agm 1 (√(1 - mixedEllipticModulus μ ^ 2)).toNNReal : ℝ)) := by
  have hk := mixedEllipticModulus_sq_lt_one μ
  have hagm : (NNReal.agm 1 (√(1 - mixedEllipticModulus μ ^ 2)).toNNReal : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (NNReal.agm_pos zero_lt_one
      (Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (by linarith)))).ne'
  rw [mixedDuffingPeriod_eq_four_div_sqrt, TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + μ ^ 2)).ne', hagm]; ring

/-- Periodicity of `mixedDuffingExactSol μ` with period `mixedDuffingPeriod μ`. -/
theorem mixedDuffingExactSol_periodic (μ : ℝ) :
    Function.Periodic (mixedDuffingExactSol μ) (mixedDuffingPeriod μ) := fun t ↦ by
  have h1 : √(1 + μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mixedDuffingExactSol_apply, show √(1 + μ ^ 2) * (t + mixedDuffingPeriod μ) =
      √(1 + μ ^ 2) * t + 4 * TauCeti.Real.legendreK (mixedEllipticModulus μ) by
    rw [mixedDuffingPeriod_eq_four_div_sqrt]; field_simp]
  exact TauCeti.Real.jacobiCn_periodic (mixedEllipticModulus_sq_lt_one μ) (√(1 + μ ^ 2) * t)

/-- Time-reversal midpoint symmetry `φR(P - t) = φR(t)`. -/
theorem mixedDuffingExactSol_midpoint_symm (μ t : ℝ) :
    mixedDuffingExactSol μ (mixedDuffingPeriod μ - t) = mixedDuffingExactSol μ t := by
  have hk := mixedEllipticModulus_sq_lt_one μ
  have h1 : √(1 + μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mixedDuffingExactSol_apply, show √(1 + μ ^ 2) * (mixedDuffingPeriod μ - t) =
      -(√(1 + μ ^ 2) * t) + 4 * TauCeti.Real.legendreK (mixedEllipticModulus μ) by
    rw [mixedDuffingPeriod_eq_four_div_sqrt]; field_simp; ring]
  rw [TauCeti.Real.jacobiCn_periodic hk (-(√(1 + μ ^ 2) * t)), TauCeti.Real.jacobiCn_neg]
  rfl

/-- Quarter-period quartic integral `I = ∫₀¹ (√(1 - x⁴))⁻¹ dx`. -/
def quarticQuarterIntegral : ℝ := ∫ x in (0 : ℝ)..1, (√(1 - x ^ 4))⁻¹

/-- Definitional equality for `quarticQuarterIntegral`. -/
theorem quarticQuarterIntegral_def :
    quarticQuarterIntegral = ∫ x in (0 : ℝ)..1, (√(1 - x ^ 4))⁻¹ := (rfl)

/-- Identification `quarticQuarterIntegral = K(-1)` in parameter form (`ellipticKParam (-1)`). -/
theorem quarticQuarterIntegral_eq_ellipticKParam_neg_one :
    quarticQuarterIntegral = TauCeti.Real.ellipticKParam (-1) := by
  rw [quarticQuarterIntegral_def,
    TauCeti.Real.ellipticKParam_eq_jacobi_integral (by norm_num : (-1 : ℝ) < 1)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [show 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) by ring,
    Real.sqrt_mul (by nlinarith [hx.1, hx.2]), one_div]
  simp only [neg_mul, one_mul, sub_neg_eq_add]

/-- Reduction of `quarticQuarterIntegral` to `legendreK (1 / √2) / √2`. -/
theorem quarticQuarterIntegral_eq_legendreK :
    quarticQuarterIntegral = TauCeti.Real.legendreK (1 / √2) / √2 := by
  have h := TauCeti.Real.ellipticKParam_neg_sq 1
  norm_num at h; rw [quarticQuarterIntegral_eq_ellipticKParam_neg_one, h, one_div]

/-- Positivity of `quarticQuarterIntegral`. -/
theorem quarticQuarterIntegral_pos : 0 < quarticQuarterIntegral := by
  rw [quarticQuarterIntegral_eq_ellipticKParam_neg_one]
  exact TauCeti.Real.ellipticKParam_pos (by norm_num)

/-- Dimensionless angular frequency `ω̃ = 2π / (4 √2 I)` of the pure quartic oscillator. -/
def quarticDimlessFreq : ℝ := (2 * Real.pi) / (4 * √2 * quarticQuarterIntegral)

/-- Definitional equality for `quarticDimlessFreq`. -/
theorem quarticDimlessFreq_def :
    quarticDimlessFreq = (2 * Real.pi) / (4 * √2 * quarticQuarterIntegral) := (rfl)

/-- Exact Gauss AGM identity `quarticDimlessFreq = agm(1, 1 / √2)`. -/
theorem quarticDimlessFreq_eq_agm :
    quarticDimlessFreq = (NNReal.agm 1 (⟨1 / √2, by positivity⟩ : ℝ≥0) : ℝ) := by
  have hK := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm (k := 1 / √2)
    (by rw [one_div, inv_pow, Real.sq_sqrt two_pos.le]; norm_num)
  have harg : (√(1 - (1 / √2) ^ 2)).toNNReal = (⟨1 / √2, by positivity⟩ : ℝ≥0) := by
    apply NNReal.eq; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    change √(1 - (1 / √2) ^ 2) = 1 / √2
    rw [one_div, inv_pow, Real.sq_sqrt two_pos.le,
      show (1 : ℝ) - 2⁻¹ = (√2)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt two_pos.le]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hagm : (NNReal.agm 1 (⟨1 / √2, by positivity⟩ : ℝ≥0) : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (NNReal.agm_pos zero_lt_one (by change (0 : ℝ) < 1 / √2; positivity)).ne'
  rw [quarticDimlessFreq_def, quarticQuarterIntegral_eq_legendreK, hK, harg]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', hagm]; norm_num

/-- Tight numerical enclosure `0.84720 < quarticDimlessFreq < 0.84723` from two AGM iterations. -/
theorem quarticDimlessFreq_bounds :
    0.84720 < quarticDimlessFreq ∧ quarticDimlessFreq < 0.84723 := by
  rw [quarticDimlessFreq_eq_agm]
  let r : ℝ≥0 := ⟨1 / √2, by positivity⟩
  have hsqrt2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have hr_lo : (0.70710676 : ℝ) < r := by
    rw [show (r : ℝ) = 1 / √2 from rfl, lt_div_iff₀ hsqrt2]
    linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 1.4142136 ^ 2)]
  have hr_hi : (r : ℝ) < 0.70710682 := by
    rw [show (r : ℝ) = 1 / √2 from rfl, div_lt_iff₀ hsqrt2]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1.4142135 : ℝ) ^ 2 < 2)]
  have ha0 : ((NNReal.agmSequences 1 r 0).1 : ℝ) = √(r : ℝ) := by simp
  have ha0_lo : (0.840896 : ℝ) < (NNReal.agmSequences 1 r 0).1 :=
    ha0 ▸ Real.lt_sqrt_of_sq_lt (by linarith)
  have ha0_hi : ((NNReal.agmSequences 1 r 0).1 : ℝ) < 0.840897 :=
    ha0 ▸ Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have hb0 : ((NNReal.agmSequences 1 r 0).2 : ℝ) = (1 + r) / 2 := by simp
  have ha1 : (0.84720 : ℝ) < (NNReal.agmSequences 1 r 1).1 := by
    rw [NNReal.agmSequences_succ', Real.coe_sqrt, NNReal.coe_mul]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hb1 : ((NNReal.agmSequences 1 r 1).2 : ℝ) < 0.84723 := by
    rw [NNReal.agmSequences_succ', NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]; linarith
  exact ⟨ha1.trans_le (NNReal.coe_le_coe.mpr (NNReal.agmSequences_fst_le_agm 1)),
    (NNReal.coe_le_coe.mpr (NNReal.agm_le_agmSequences_snd 1)).trans_lt hb1⟩

/-- Dimensionless angular frequency `ω(μ) = 2π / P(μ)` of the reduced mixed Duffing oscillator. -/
def mixedDimlessFreq (μ : ℝ) : ℝ := 2 * Real.pi / mixedDuffingPeriod μ

/-- Definitional equality for `mixedDimlessFreq`. -/
theorem mixedDimlessFreq_def (μ : ℝ) :
    mixedDimlessFreq μ = 2 * Real.pi / mixedDuffingPeriod μ := (rfl)

/-- At `μ = 0`, `mixedDimlessFreq 0` coincides with `quarticDimlessFreq`. -/
theorem mixedDimlessFreq_zero_eq : mixedDimlessFreq 0 = quarticDimlessFreq := by
  rw [mixedDimlessFreq_def, quarticDimlessFreq_def, mixedDuffingPeriod_def,
    quarticQuarterIntegral_eq_legendreK,
    show mixedEllipticModulus 0 = 1 / √2 by rw [mixedEllipticModulus_def, one_div]; simp]
  ring_nf

/-- Physical angular frequency `√lam * amp * mixedDimlessFreq (m / (√lam * amp))`. -/
def mixedPhysicalFreq (m lam amp : ℝ) : ℝ :=
  √lam * amp * mixedDimlessFreq (m / (√lam * amp))

/-- Definitional equality for `mixedPhysicalFreq`. -/
theorem mixedPhysicalFreq_def (m lam amp : ℝ) :
    mixedPhysicalFreq m lam amp = √lam * amp * mixedDimlessFreq (m / (√lam * amp)) := (rfl)

/-! ### 4. Quadrature Change of Variables and Leading-Order Frequency Identity -/

/-- Trigonometric substitution `x = cos θ` on `[0, π / 2]` for the quartic quadrature. -/
theorem quarticQuarterIntegral_cos_subst {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    √2 * ∫ x in (Real.cos θ)..1, (√(1 - x ^ 4))⁻¹ =
      √2 * ∫ t in (0 : ℝ)..θ, (√(2 - Real.sin t ^ 2))⁻¹ := by
  have hsub :
      (∫ t in (0 : ℝ)..θ, ((fun x ↦ (√(1 - x ^ 4))⁻¹) ∘ Real.cos) t * (-Real.sin t)) =
        ∫ x in (Real.cos 0)..(Real.cos θ), (√(1 - x ^ 4))⁻¹ :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos Real.continuous_cos.continuousOn
      (fun t _ ↦ Real.hasDerivAt_cos t) fun t ht ↦ by
        rw [min_eq_left hθ.1, max_eq_right hθ.1] at ht
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
          (by linarith [ht.2, hθ.2, Real.pi_pos]))
  rw [Real.cos_zero, intervalIntegral.integral_symm (Real.cos θ) 1] at hsub
  have heq : (∫ t in (0 : ℝ)..θ, ((fun x ↦ (√(1 - x ^ 4))⁻¹) ∘ Real.cos) t * (-Real.sin t)) =
      -∫ t in (0 : ℝ)..θ, (√(2 - Real.sin t ^ 2))⁻¹ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hθ.1] at ht
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hθ.2, Real.pi_pos])
    dsimp only [Function.comp_def]
    rw [show 1 - Real.cos t ^ 4 = Real.sin t ^ 2 * (2 - Real.sin t ^ 2) by
        rw [show Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 by ring,
          eq_sub_of_add_eq (Real.cos_sq_add_sin_sq t)]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin.le]; field_simp [hsin.ne']
  rw [heq, neg_inj] at hsub; rw [hsub]

/-- Elementary integral evaluation `∫₀^θ (1 + sin² t / 4) dt = (9 / 8) θ - sin(2 θ) / 16`. -/
theorem leadingOrderTrigApproxIntegral (θ : ℝ) :
    (∫ t in (0 : ℝ)..θ, (1 + Real.sin t ^ 2 / 4)) = 9 / 8 * θ - Real.sin (2 * θ) / 16 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 θ := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ 2 / 4) volume 0 θ :=
    ((Real.continuous_sin.pow 2).div_const 4).intervalIntegrable 0 θ
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_sin_sq, Real.sin_two_mul]
  simp only [smul_eq_mul, mul_one, sub_zero, Real.sin_zero, Real.cos_zero]; ring

/-- Leading-order Padé frequency `(m² + λ amp²)^(3/2) / (m² + (9 / 8) λ amp²)`. -/
def mixedLeadingOrderFreq (m lam amp : ℝ) : ℝ :=
  (m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ) / (m ^ 2 + 9 / 8 * lam * amp ^ 2)

/-- Definitional equality for `mixedLeadingOrderFreq`. -/
theorem mixedLeadingOrderFreq_def (m lam amp : ℝ) :
    mixedLeadingOrderFreq m lam amp =
      (m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ) / (m ^ 2 + 9 / 8 * lam * amp ^ 2) := (rfl)

/-- Algebraic identity equating `√lam * amp / (k √2 (1 + k² / 4))` with `mixedLeadingOrderFreq`. -/
theorem mixedLeadingOrderFreq_eq_padé {m lam amp : ℝ} (hlam : 0 < lam) (hamp : 0 < amp) :
    √lam * amp *
        (mixedEllipticModulus (m / (√lam * amp)) * √2 *
          (1 + mixedEllipticModulus (m / (√lam * amp)) ^ 2 / 4))⁻¹ =
      mixedLeadingOrderFreq m lam amp := by
  set c : ℝ := √lam * amp
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hlam) hamp
  have hc2 : c ^ 2 = lam * amp ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  set μ : ℝ := m / c
  have h1μ : 0 < 1 + μ ^ 2 := by positivity
  have hk2_sq : mixedEllipticModulus μ * √2 = (√(1 + μ ^ 2))⁻¹ := by
    rw [mixedEllipticModulus_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr h1μ).ne']
  have hsq : m ^ 2 + lam * amp ^ 2 = c ^ 2 * (1 + μ ^ 2) := by
    dsimp [μ]; field_simp [hc2, hc.ne']; rw [hc2]; ring
  have hnum : (m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ) = c ^ 3 * (1 + μ ^ 2) * √(1 + μ ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]; ring
  have h98 : m ^ 2 + 9 / 8 * lam * amp ^ 2 = c ^ 2 * (μ ^ 2 + 9 / 8) := by
    dsimp [μ]; field_simp [hc2, hc.ne']; rw [hc2]; ring
  rw [mixedLeadingOrderFreq_def, hnum, h98, hk2_sq, mixedEllipticModulus_sq]
  field_simp [hc.ne', (Real.sqrt_pos.mpr h1μ).ne', (by positivity : (μ ^ 2 + 9 / 8) ≠ 0),
    (by positivity : (1 + (2 * (1 + μ ^ 2))⁻¹ / 4) ≠ 0)]; ring

/-! ### 5. Variational Trial Profile and Action Optimization -/

/-- Variational trial profile `θ ↦ cos θ * (1 - ε * sin² θ)` for the quartic oscillator. -/
def quarticTrialProfile (ε θ : ℝ) : ℝ := Real.cos θ * (1 - ε * Real.sin θ ^ 2)

/-- Definitional equality for `quarticTrialProfile`. -/
theorem quarticTrialProfile_def (ε θ : ℝ) :
    quarticTrialProfile ε θ = Real.cos θ * (1 - ε * Real.sin θ ^ 2) := (rfl)

/-- Evaluation lemma for `quarticTrialProfile`. -/
@[simp]
theorem quarticTrialProfile_apply (ε θ : ℝ) :
    quarticTrialProfile ε θ = Real.cos θ * (1 - ε * Real.sin θ ^ 2) := (rfl)

/-- Derivative of `quarticTrialProfile ε` with respect to `θ`. -/
theorem hasDerivAt_quarticTrialProfile (ε θ : ℝ) :
    HasDerivAt (quarticTrialProfile ε) (Real.sin θ * (-1 + ε - 3 * ε * Real.cos θ ^ 2)) θ := by
  have hd :=
    (Real.hasDerivAt_cos θ).mul (((Real.hasDerivAt_sin θ).pow 2).const_mul ε |>.const_sub 1)
  rw [funext (quarticTrialProfile_apply ε)]
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]
  linear_combination (ε * Real.sin θ) * Real.sin_sq_add_cos_sq θ

/-- `2π`-periodicity of `quarticTrialProfile ε`. -/
theorem periodic_quarticTrialProfile (ε : ℝ) :
    Function.Periodic (quarticTrialProfile ε) (2 * Real.pi) := fun θ ↦ by
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Reflection symmetry `quarticTrialProfile ε (2π - θ) = quarticTrialProfile ε θ`. -/
theorem quarticTrialProfile_two_pi_sub (ε θ : ℝ) :
    quarticTrialProfile ε (2 * Real.pi - θ) = quarticTrialProfile ε θ := by
  simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]

/-- Dimensionless trial action over `[0, 2π]` for frequency `ω` and parameter `ε`. -/
def quarticTrialAction (ω ε : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (ω ^ 2 * (deriv (quarticTrialProfile ε) θ) ^ 2 / 2 - quarticTrialProfile ε θ ^ 4 / 4)

/-- Definitional equality for `quarticTrialAction`. -/
theorem quarticTrialAction_def (ω ε : ℝ) :
    quarticTrialAction ω ε =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ω ^ 2 * (deriv (quarticTrialProfile ε) θ) ^ 2 / 2 -
          quarticTrialProfile ε θ ^ 4 / 4) := (rfl)

private lemma integral_cos_pow_evals :
    (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 2 * Real.pi ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4) = 3 * Real.pi / 4 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 6) = 5 * Real.pi / 8 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 8) = 35 * Real.pi / 64 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 10) = 63 * Real.pi / 128 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 12) = 231 * Real.pi / 512 := by
  let I (n : ℕ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ n
  have step (n : ℕ) (v : ℝ) (hv : I n = v) : I (n + 2) = ((n : ℝ) + 1) / (n + 2) * v := by
    dsimp [I] at *; rw [integral_cos_pow, hv]; simp
  have h0 : I 0 = 2 * Real.pi := by simp [I]
  have h2 : I 2 = Real.pi := (step 0 _ h0).trans (by push_cast; ring)
  have h4 : I 4 = 3 * Real.pi / 4 := (step 2 _ h2).trans (by push_cast; ring)
  have h6 : I 6 = 5 * Real.pi / 8 := (step 4 _ h4).trans (by push_cast; ring)
  have h8 : I 8 = 35 * Real.pi / 64 := (step 6 _ h6).trans (by push_cast; ring)
  have h10 : I 10 = 63 * Real.pi / 128 := (step 8 _ h8).trans (by push_cast; ring)
  have h12 : I 12 = 231 * Real.pi / 512 := (step 10 _ h10).trans (by push_cast; ring)
  exact ⟨by simp, h2, h4, h6, h8, h10, h12⟩

/-- Exact polynomial evaluation of the trial action `quarticTrialAction ω ε`. -/
theorem quarticTrialAction_eq_poly (ω ε : ℝ) :
    quarticTrialAction ω ε =
      Real.pi * ω ^ 2 / 16 * (8 - 4 * ε + 5 * ε ^ 2) -
        Real.pi / 2048 * (384 - 256 * ε + 144 * ε ^ 2 - 48 * ε ^ 3 + 7 * ε ^ 4) := by
  let c0 := ω ^ 2 * (-1 + ε) ^ 2 / 2; let c8 := -(6 * ε ^ 2 * (1 - ε) ^ 2) / 4
  let c2 := ω ^ 2 * (-(-1 + ε) ^ 2 - 6 * ε * (-1 + ε)) / 2
  let c4 := ω ^ 2 * (6 * ε * (-1 + ε) + 9 * ε ^ 2) / 2 - (1 - ε) ^ 4 / 4
  let c6 := ω ^ 2 * (-9 * ε ^ 2) / 2 - (4 * ε * (1 - ε) ^ 3) / 4
  let c10 := -(4 * ε ^ 3 * (1 - ε)) / 4; let c12 := -(ε ^ 4) / 4
  have hintegrand : ∀ θ : ℝ,
      ω ^ 2 * (deriv (quarticTrialProfile ε) θ) ^ 2 / 2 - quarticTrialProfile ε θ ^ 4 / 4 =
        c0 * (1 : ℝ) + c2 * Real.cos θ ^ 2 + c4 * Real.cos θ ^ 4 + c6 * Real.cos θ ^ 6 +
          c8 * Real.cos θ ^ 8 + c10 * Real.cos θ ^ 10 + c12 * Real.cos θ ^ 12 := fun θ ↦ by
    rw [(hasDerivAt_quarticTrialProfile ε θ).deriv, quarticTrialProfile_apply, mul_pow, mul_pow,
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
    dsimp [c0, c2, c4, c6, c8, c10, c12]; ring
  rw [quarticTrialAction_def]; simp_rw [hintegrand]
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  obtain ⟨h0, h2, h4, h6, h8, h10, h12⟩ := integral_cos_pow_evals
  rw [h0, h2, h4, h6, h8, h10, h12]; dsimp [c0, c2, c4, c6, c8, c10, c12]; ring

/-- Derivative of `quarticTrialAction ω` with respect to the variational parameter `ε`. -/
theorem hasDerivAt_quarticTrialAction (ω ε : ℝ) :
    HasDerivAt (quarticTrialAction ω)
      (Real.pi / 512 *
        (64 * ω ^ 2 * (-2 + 5 * ε) - (-64 + 72 * ε - 36 * ε ^ 2 + 7 * ε ^ 3))) ε := by
  rw [funext (quarticTrialAction_eq_poly ω)]
  have hid := hasDerivAt_id ε
  have h1 := ((((hid.const_mul 4).const_sub 8).add ((hid.pow 2).const_mul 5)).const_mul
    (Real.pi * ω ^ 2 / 16))
  have h2 := ((((((hid.const_mul 256).const_sub 384).add ((hid.pow 2).const_mul 144)).sub
    ((hid.pow 3).const_mul 48)).add ((hid.pow 4).const_mul 7)).const_mul (Real.pi / 2048))
  refine (h1.sub h2).congr_deriv ?_
  dsimp; simp only [pow_one, mul_one]; ring

/-- Stationarity equivalence `dS/dε = 0 ↔ 64 ω² (-2 + 5 ε) = -64 + 72 ε - 36 ε² + 7 ε³`. -/
theorem quarticTrialAction_deriv_eq_zero_iff (ω ε : ℝ) :
    deriv (quarticTrialAction ω) ε = 0 ↔
      64 * ω ^ 2 * (-2 + 5 * ε) = -64 + 72 * ε - 36 * ε ^ 2 + 7 * ε ^ 3 := by
  rw [(hasDerivAt_quarticTrialAction ω ε).deriv, mul_eq_zero,
    or_iff_right (div_ne_zero Real.pi_pos.ne' (by norm_num)), sub_eq_zero]

private noncomputable def quarticStationaryResidual (ε : ℝ) : ℝ :=
  64 * quarticDimlessFreq ^ 2 * (-2 + 5 * ε) - (-64 + 72 * ε - 36 * ε ^ 2 + 7 * ε ^ 3)

private lemma hasDerivAt_quarticStationaryResidual (ε : ℝ) :
    HasDerivAt quarticStationaryResidual
      (320 * quarticDimlessFreq ^ 2 - 72 + 72 * ε - 21 * ε ^ 2) ε := by
  have hid := hasDerivAt_id ε
  have h1 := ((hid.const_mul 5).const_add (-2)).const_mul (64 * quarticDimlessFreq ^ 2)
  have h2 := (((hid.const_mul 72).const_add (-64)).sub ((hid.pow 2).const_mul 36)).add
    ((hid.pow 3).const_mul 7)
  change HasDerivAt (fun x ↦ 64 * quarticDimlessFreq ^ 2 * (-2 + 5 * x) -
    (-64 + 72 * x - 36 * x ^ 2 + 7 * x ^ 3)) _ ε
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq, Nat.reduceSub, pow_one, mul_one]; ring

private lemma strictMonoOn_quarticStationaryResidual :
    StrictMonoOn quarticStationaryResidual (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun ε ↦
      (hasDerivAt_quarticStationaryResidual ε).continuousAt).continuousOn fun ε hε ↦ ?_
  rw [interior_Icc] at hε; rw [(hasDerivAt_quarticStationaryResidual ε).deriv]
  have hω2 : 0.717747 < quarticDimlessFreq ^ 2 := by nlinarith [quarticDimlessFreq_bounds.1]
  nlinarith [hε.1, hε.2]

private lemma quarticStationaryResidual_bounds :
    quarticStationaryResidual 0.1703 < 0 ∧ 0 < quarticStationaryResidual 0.1705 := by
  obtain ⟨hlo, hhi⟩ := quarticDimlessFreq_bounds
  have hω2_lo : 0.71774784 < quarticDimlessFreq ^ 2 := by nlinarith
  have hω2_hi : quarticDimlessFreq ^ 2 < 0.71779868 := by nlinarith
  dsimp [quarticStationaryResidual]; constructor <;> nlinarith

/-- Existence and uniqueness of the stationary point `ε ∈ [0, 1]` at `quarticDimlessFreq`. -/
theorem existsUnique_quarticOptimalEps :
    ∃! ε ∈ Set.Icc (0 : ℝ) 1, deriv (quarticTrialAction quarticDimlessFreq) ε = 0 := by
  have hcont : ContinuousOn quarticStationaryResidual (Icc 0.1703 0.1705) :=
    (continuous_iff_continuousAt.mpr fun ε ↦
      (hasDerivAt_quarticStationaryResidual ε).continuousAt).continuousOn
  obtain ⟨hneg, hpos⟩ := quarticStationaryResidual_bounds
  obtain ⟨ε₀, hε₀_mem, hε₀_eq⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hneg.le, hpos.le⟩
  have hε₀_Icc : ε₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hε₀_mem.1], by linarith [hε₀_mem.2]⟩
  refine ⟨ε₀, ⟨hε₀_Icc, ?_⟩, fun ε ⟨hε_Icc, hε⟩ ↦ ?_⟩
  · rw [quarticTrialAction_deriv_eq_zero_iff]; exact sub_eq_zero.mp hε₀_eq
  · rw [quarticTrialAction_deriv_eq_zero_iff, ← sub_eq_zero] at hε
    exact strictMonoOn_quarticStationaryResidual.injOn hε_Icc hε₀_Icc (hε.trans hε₀_eq.symm)

/-- Optimal variational parameter `ε_* ∈ [0, 1]` minimizing the quartic trial action. -/
def quarticOptimalEps : ℝ := Classical.choose existsUnique_quarticOptimalEps.exists

/-- Definitional equality for `quarticOptimalEps`. -/
theorem quarticOptimalEps_def :
    quarticOptimalEps = Classical.choose existsUnique_quarticOptimalEps.exists := (rfl)

/-- Membership `quarticOptimalEps ∈ [0, 1]`. -/
theorem quarticOptimalEps_mem : quarticOptimalEps ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_quarticOptimalEps.exists).1

/-- Stationarity `deriv (quarticTrialAction quarticDimlessFreq) quarticOptimalEps = 0`. -/
theorem quarticOptimalEps_spec :
    deriv (quarticTrialAction quarticDimlessFreq) quarticOptimalEps = 0 :=
  (Classical.choose_spec existsUnique_quarticOptimalEps.exists).2

private lemma quarticStationaryResidual_optimal :
    quarticStationaryResidual quarticOptimalEps = 0 :=
  sub_eq_zero.mpr
    ((quarticTrialAction_deriv_eq_zero_iff quarticDimlessFreq quarticOptimalEps).mp
      quarticOptimalEps_spec)

/-- Sharp enclosure `0.1703 < quarticOptimalEps < 0.1705`. -/
theorem quarticOptimalEps_bounds : 0.1703 < quarticOptimalEps ∧ quarticOptimalEps < 0.1705 := by
  obtain ⟨hneg, hpos⟩ := quarticStationaryResidual_bounds
  rw [← quarticStationaryResidual_optimal] at hneg hpos
  exact ⟨(strictMonoOn_quarticStationaryResidual.lt_iff_lt
      ⟨by norm_num, by norm_num⟩ quarticOptimalEps_mem).mp hneg,
    (strictMonoOn_quarticStationaryResidual.lt_iff_lt
      quarticOptimalEps_mem ⟨by norm_num, by norm_num⟩).mp hpos⟩

/-- Strict global minimality of `quarticOptimalEps` on `[0, 1]`. -/
theorem quarticTrialAction_quarticOptimalEps_lt {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hne : ε ≠ quarticOptimalEps) :
    quarticTrialAction quarticDimlessFreq quarticOptimalEps <
      quarticTrialAction quarticDimlessFreq ε := by
  have hdiff := hasDerivAt_quarticTrialAction quarticDimlessFreq
  have hcont : ContinuousOn (quarticTrialAction quarticDimlessFreq) (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hdiff x).continuousAt).continuousOn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_of_deriv_neg (convex_Icc 0 quarticOptimalEps)
      (hcont.mono (Set.Icc_subset_Icc_right quarticOptimalEps_mem.2)) (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hdiff x).deriv]
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans quarticOptimalEps_mem.2⟩
        exact mul_neg_of_pos_of_neg (by positivity) ((strictMonoOn_quarticStationaryResidual
          hxIcc quarticOptimalEps_mem hx.2).trans_eq quarticStationaryResidual_optimal))
      ⟨hε.1, hlt.le⟩ ⟨quarticOptimalEps_mem.1, le_rfl⟩ hlt
  · exact strictMonoOn_of_deriv_pos (convex_Icc quarticOptimalEps 1)
      (hcont.mono (Set.Icc_subset_Icc_left quarticOptimalEps_mem.1)) (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hdiff x).deriv]
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨quarticOptimalEps_mem.1.trans hx.1.le, hx.2.le⟩
        exact mul_pos (by positivity) (quarticStationaryResidual_optimal.symm.trans_lt
          (strictMonoOn_quarticStationaryResidual quarticOptimalEps_mem hxIcc hx.1)))
      ⟨le_rfl, quarticOptimalEps_mem.2⟩ ⟨hgt.le, hε.2⟩ hgt

end Papers.arxiv_2401_13083
