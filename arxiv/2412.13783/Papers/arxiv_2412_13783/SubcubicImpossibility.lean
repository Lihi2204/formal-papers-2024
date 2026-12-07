module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier López-Pedrares, Marcos
   Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri, "Minimum nonlinearity for
   pattern-forming Turing instability in a mathematical autocatalytic model", arXiv:2412.13783
   (v2), https://arxiv.org/abs/2412.13783. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13783.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Impossibility of Turing Instability for Subcubic Nonlinearities ($\beta = 0$ and $\beta = 1$)

Formalization of Sections 3.1 and 3.2 (`main.tex:257–418`) of
*Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic
model* (`arXiv:2412.13783v2`), proving that Turing diffusion-driven instability cannot occur for
either the $\beta = 0$ ($u^\alpha$) or $\beta = 1$ ($u v$) reaction kinetics.

## Main declarations

- `Papers.«arxiv-2412.13783».betaZeroJacobian`,
  `hasFDerivAt_autocatalyticRpow_betaZero`, `betaZero_steady_state_bounds`,
  `turingCond1_betaZero`, `turingCond2_betaZero`: Jacobian, steady-state bounds, and homogeneous
  linear stability Conditions 1–2 for the $\beta = 0$ ($u^\alpha$) system.
- `Papers.«arxiv-2412.13783».betaZeroVertexX`, `betaZeroVertexY`, `betaZeroVertexX_neg`,
  `betaZeroVertexY_nonpos`, `dispersionDetFull_betaZero_pos`,
  `not_hasTuringInstability_betaZero`, `not_hasTuringInstability_autocatalytic_zero`: parabola
  vertex analysis and impossibility of Turing instability for $\beta = 0$.
- `Papers.«arxiv-2412.13783».betaOne_steady_state_iff`,
  `betaOne_nonneg_steady_state_dichotomy`: exact steady states `(1, 0)` and
  `((F + k) / λ, (F / λ) * ((λ - F - k) / (F + k)))` and nonnegativity dichotomy for $\beta = 1$.
- `Papers.«arxiv-2412.13783».not_hasTuringInstability_betaOne_trivial`,
  `not_hasTuringInstability_betaOne_nontrivial`, `not_hasTuringInstability_betaOne`,
  `not_isTuringUnstable_tauCeti_betaOne`: contradiction between Turing Conditions 2 and 3 at both
  fixed points and global impossibility of Turing instability for $\beta = 1$.

## Source correspondence

- `main.tex:257–340` (`fig:parabola`): Section 3.1, Case $u^\alpha$ ($\beta = 0$).
- `main.tex:342–418` (`bifurcation_beta1`): Section 3.2, Case $u v$ ($\beta = 1$).
-/

open scoped Matrix

namespace Papers.arxiv_2412_13783

@[expose] public section

/-! ### 1. Section 3.1: Case $u^\alpha$ ($\beta = 0$) (`main.tex:257–340`) -/

/-- Exact Jacobian matrix `A(u₀)` of the `β = 0` (`u^α`) autocatalytic reaction system
(`main.tex:283`, corrected for the extraneous factor of `2`). -/
noncomputable def betaZeroJacobian (lam F k α u₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix2
    (-lam * α * u₀ ^ (α - 1) - F)
    0
    (lam * α * u₀ ^ (α - 1))
    (-(F + k))

theorem betaZeroJacobian_def (lam F k α u₀ : ℝ) :
    betaZeroJacobian lam F k α u₀ =
      jacobianMatrix2
        (-lam * α * u₀ ^ (α - 1) - F)
        0
        (lam * α * u₀ ^ (α - 1))
        (-(F + k)) := rfl

@[simp, grind =] theorem betaZeroJacobian_zero_zero (lam F k α u₀ : ℝ) :
    betaZeroJacobian lam F k α u₀ 0 0 = -lam * α * u₀ ^ (α - 1) - F := rfl

@[simp, grind =] theorem betaZeroJacobian_zero_one (lam F k α u₀ : ℝ) :
    betaZeroJacobian lam F k α u₀ 0 1 = 0 := rfl

@[simp, grind =] theorem betaZeroJacobian_one_zero (lam F k α u₀ : ℝ) :
    betaZeroJacobian lam F k α u₀ 1 0 = lam * α * u₀ ^ (α - 1) := rfl

@[simp, grind =] theorem betaZeroJacobian_one_one (lam F k α u₀ : ℝ) :
    betaZeroJacobian lam F k α u₀ 1 1 = -(F + k) := rfl

/-- For `α = 1`, `betaZeroJacobian` coincides with `autocatalyticJacobian` at `β = 0` for every
`(u₀, v₀)`. -/
theorem betaZeroJacobian_one_eq_autocatalyticJacobian (lam F k u₀ v₀ : ℝ) :
    betaZeroJacobian lam F k 1 u₀ = autocatalyticJacobian lam F k 0 u₀ v₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fréchet derivative of the `β = 0` reaction vector field `(u, v) ↦ (f(u, v), g(u, v))` at
`(u₀, v₀)` with `0 < u₀`, confirming `betaZeroJacobian` is the exact Jacobian matrix. -/
theorem hasFDerivAt_autocatalyticRpow_betaZero (lam F k α : ℝ) {u₀ : ℝ} (hu₀ : 0 < u₀) (v₀ : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦
        (autocatalyticFRpow lam F α 0 p.1 p.2, autocatalyticGRpow lam F k α 0 p.1 p.2))
      (ODE.prodMatrixCLM (betaZeroJacobian lam F k α u₀)) (u₀, v₀) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_snd
  have hupow : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ α)
      ((α * u₀ ^ (α - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hu₀.ne')).comp_hasFDerivAt (u₀, v₀) hu
  have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ autocatalyticFRpow lam F α 0 p.1 p.2)
      ((-lam) • ((α * u₀ ^ (α - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        F • (0 - ContinuousLinearMap.fst ℝ ℝ ℝ)) (u₀, v₀) := by
    convert (hupow.const_mul (-lam)).add
      (((hasFDerivAt_const (1 : ℝ) (u₀, v₀)).sub hu).const_mul F) using 1
    ext p
    simp [autocatalyticFRpow_apply]
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ autocatalyticGRpow lam F k α 0 p.1 p.2)
      (lam • ((α * u₀ ^ (α - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (F + k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    convert (hupow.const_mul lam).sub (hv.const_mul (F + k)) using 1
    ext p
    simp [autocatalyticGRpow_apply]
  refine HasFDerivAt.congr_fderiv (hf.prodMk hg) ?_
  ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

/-- Any nonnegative steady state `(u₀, v₀)` (`0 ≤ u₀`) of the `β = 0` (`u^α`) system with positive
parameters satisfies `0 < u₀ < 1`, `0 < v₀`, and `v₀ = lam * u₀ ^ α / (F + k)`. -/
theorem betaZero_steady_state_bounds {lam F k α u₀ v₀ : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀)
    (hss : autocatalyticFRpow lam F α 0 u₀ v₀ = 0 ∧
      autocatalyticGRpow lam F k α 0 u₀ v₀ = 0) :
    0 < u₀ ∧ u₀ < 1 ∧ 0 < v₀ ∧ v₀ = lam * u₀ ^ α / (F + k) := by
  obtain ⟨hf0, hg0⟩ := hss
  simp only [autocatalyticFRpow_apply, autocatalyticGRpow_apply, Real.rpow_zero, mul_one] at hf0 hg0
  have hu₀_pos : 0 < u₀ := by
    refine hu₀.lt_of_ne' fun h0 ↦ ?_
    rw [h0, Real.zero_rpow hα.ne', mul_zero, zero_add, sub_zero, mul_one] at hf0
    exact hF.ne' hf0
  have hupow_pos : 0 < u₀ ^ α := Real.rpow_pos_of_pos hu₀_pos α
  have hu₀_lt : u₀ < 1 := by
    have h1 : 0 < F * (1 - u₀) := by nlinarith
    have h2 : 0 < 1 - u₀ := pos_of_mul_pos_right h1 hF.le
    linarith
  have hv₀_eq : v₀ = lam * u₀ ^ α / (F + k) := by
    have hFk : F + k ≠ 0 := by linarith
    field_simp [hFk]
    linarith
  have hv₀_pos : 0 < v₀ := by
    rw [hv₀_eq]
    exact div_pos (mul_pos hlam hupow_pos) (by linarith)
  exact ⟨hu₀_pos, hu₀_lt, hv₀_pos, hv₀_eq⟩

/-- Turing Condition 1 (`tr(A) < 0`) always holds for the `β = 0` Jacobian (`main.tex:288`). -/
theorem turingCond1_betaZero {lam F k α u₀ : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    turingCond1 (betaZeroJacobian lam F k α u₀) := by
  rw [turingCond1_iff, Matrix.trace_fin_two]
  simp only [betaZeroJacobian_zero_zero, betaZeroJacobian_one_one]
  have hterm : 0 ≤ lam * α * u₀ ^ (α - 1) :=
    mul_nonneg (mul_nonneg hlam.le hα.le) (Real.rpow_nonneg hu₀ _)
  linarith

/-- Turing Condition 2 (`det(A) > 0`) always holds for the `β = 0` Jacobian (`main.tex:289`). -/
theorem turingCond2_betaZero {lam F k α u₀ : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    turingCond2 (betaZeroJacobian lam F k α u₀) := by
  rw [turingCond2_iff, Matrix.det_fin_two]
  simp only [betaZeroJacobian_zero_zero, betaZeroJacobian_zero_one, betaZeroJacobian_one_zero,
    betaZeroJacobian_one_one, zero_mul, sub_zero]
  have hterm : 0 ≤ lam * α * u₀ ^ (α - 1) :=
    mul_nonneg (mul_nonneg hlam.le hα.le) (Real.rpow_nonneg hu₀ _)
  nlinarith

/-- Abscissa `V_x = (Dv * fu + Du * gv) / (2 * Du * Dv)` of the vertex of the triangular
dispersion parabola `x ↦ (fu - x * Du) * (gv - x * Dv)` (`main.tex:305`, eq. `(9)`). -/
noncomputable def betaZeroVertexX (fu gv Du Dv : ℝ) : ℝ :=
  (Dv * fu + Du * gv) / (2 * Du * Dv)

theorem betaZeroVertexX_def (fu gv Du Dv : ℝ) :
    betaZeroVertexX fu gv Du Dv = (Dv * fu + Du * gv) / (2 * Du * Dv) := rfl

@[simp, grind =] theorem betaZeroVertexX_apply (fu gv Du Dv : ℝ) :
    betaZeroVertexX fu gv Du Dv = (Dv * fu + Du * gv) / (2 * Du * Dv) := rfl

/-- Ordinate `V_y = Δ(V_x)` of the vertex of the triangular dispersion parabola
(`main.tex:306`, eq. `(9)`). -/
noncomputable def betaZeroVertexY (fu gv Du Dv : ℝ) : ℝ :=
  dispersionDetDiag (jacobianMatrix2 fu 0 0 gv) Du Dv (betaZeroVertexX fu gv Du Dv)

theorem betaZeroVertexY_def (fu gv Du Dv : ℝ) :
    betaZeroVertexY fu gv Du Dv =
      dispersionDetDiag (jacobianMatrix2 fu 0 0 gv) Du Dv (betaZeroVertexX fu gv Du Dv) := rfl

@[simp, grind =] theorem betaZeroVertexY_apply (fu gv Du Dv : ℝ) :
    betaZeroVertexY fu gv Du Dv =
      dispersionDetDiag (jacobianMatrix2 fu 0 0 gv) Du Dv (betaZeroVertexX fu gv Du Dv) := rfl

/-- When `fu < 0`, `gv < 0`, `0 < Du`, and `0 < Dv`, the dispersion parabola vertex lies strictly
in the left half-plane `V_x < 0` (`main.tex:305`). -/
theorem betaZeroVertexX_neg {fu gv Du Dv : ℝ}
    (hfu : fu < 0) (hgv : gv < 0) (hDu : 0 < Du) (hDv : 0 < Dv) :
    betaZeroVertexX fu gv Du Dv < 0 := by
  rw [betaZeroVertexX_apply]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- Closed-form identity `V_y = -(Dv * fu - Du * gv)² / (4 * Du * Dv)` for the dispersion
parabola vertex ordinate when `Du ≠ 0` and `Dv ≠ 0`. -/
theorem betaZeroVertexY_eq {fu gv Du Dv : ℝ} (hDu : Du ≠ 0) (hDv : Dv ≠ 0) :
    betaZeroVertexY fu gv Du Dv = -(Dv * fu - Du * gv) ^ 2 / (4 * Du * Dv) := by
  rw [betaZeroVertexY_apply, dispersionDetDiag_apply, betaZeroVertexX_apply]
  simp only [jacobianMatrix2_zero_zero, jacobianMatrix2_one_one]
  field_simp [hDu, hDv]
  ring

/-- For `0 < Du` and `0 < Dv`, the global minimum `V_y = Δ(V_x)` at the negative-abscissa vertex
satisfies `V_y ≤ 0` (correcting the sign in `main.tex:306`). -/
theorem betaZeroVertexY_nonpos {fu gv Du Dv : ℝ} (hDu : 0 < Du) (hDv : 0 < Dv) :
    betaZeroVertexY fu gv Du Dv ≤ 0 := by
  rw [betaZeroVertexY_eq hDu.ne' hDv.ne']
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Because `V_x < 0` and `0 < Du * Dv`, the dispersion determinant `dispersionDetFull` of
`betaZeroJacobian` is strictly positive at every squared wavenumber `m ^ 2` (`main.tex:311`). -/
theorem dispersionDetFull_betaZero_pos {lam F k α u₀ Du Dv : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀)
    (hDu : 0 < Du) (hDv : 0 < Dv) (m : ℝ) :
    0 < dispersionDetFull (betaZeroJacobian lam F k α u₀) Du Dv (m ^ 2) := by
  have hoff : (betaZeroJacobian lam F k α u₀) 0 1 * (betaZeroJacobian lam F k α u₀) 1 0 = 0 := by
    simp
  rw [dispersionDetFull_eq_dispersionDetDiag hoff, dispersionDetDiag_apply]
  simp only [betaZeroJacobian_zero_zero, betaZeroJacobian_one_one]
  have hterm : 0 ≤ lam * α * u₀ ^ (α - 1) :=
    mul_nonneg (mul_nonneg hlam.le hα.le) (Real.rpow_nonneg hu₀ _)
  have hfu : -lam * α * u₀ ^ (α - 1) - F < 0 := by linarith
  have hgv : -(F + k) < 0 := by linarith
  have hlin : Dv * (-lam * α * u₀ ^ (α - 1) - F) + Du * (-(F + k)) < 0 := by nlinarith
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  nlinarith [mul_pos hDu hDv, sq_nonneg (m ^ 2)]

/-- Turing Condition 3 never holds for `betaZeroJacobian` (`main.tex:311`). -/
theorem not_turingCond3_betaZero {lam F k α u₀ Du Dv : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀)
    (hDu : 0 < Du) (hDv : 0 < Dv) :
    ¬ turingCond3 (betaZeroJacobian lam F k α u₀) Du Dv := by
  rw [turingCond3_iff]
  push Not
  exact fun m ↦ (dispersionDetFull_betaZero_pos hlam hF hk hα hu₀ hDu hDv m).le

/-- Impossibility of Turing instability for the `β = 0` (`u^α`) system (`main.tex:311`). -/
theorem not_hasTuringInstability_betaZero {lam F k α u₀ : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hα : 0 < α) (hu₀ : 0 ≤ u₀) (Du Dv : ℝ) :
    ¬ HasTuringInstability (betaZeroJacobian lam F k α u₀) Du Dv := by
  rw [hasTuringInstability_iff]
  rintro ⟨hDu, hDv, _, _, hc3⟩
  exact not_turingCond3_betaZero hlam hF hk hα hu₀ hDu hDv hc3

/-- Impossibility of Turing instability for `autocatalyticJacobian` at `β = 0` for arbitrary
`(u₀, v₀)`. -/
theorem not_hasTuringInstability_autocatalytic_zero {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (u₀ v₀ Du Dv : ℝ) :
    ¬ HasTuringInstability (autocatalyticJacobian lam F k 0 u₀ v₀) Du Dv := by
  have hjac : autocatalyticJacobian lam F k 0 u₀ v₀ = betaZeroJacobian lam F k 1 0 := by
    rw [← betaZeroJacobian_one_eq_autocatalyticJacobian lam F k u₀ v₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hjac]
  exact not_hasTuringInstability_betaZero hlam hF hk zero_lt_one le_rfl Du Dv

/-! ### 2. Section 3.2: Case $u v$ ($\beta = 1$) (`main.tex:342–418`) -/

/-- Exact characterization of homogeneous steady states for `β = 1` (`main.tex:378–383`):
either `(1, 0)` or `((F + k) / λ, (F / λ) * ((λ - F - k) / (F + k)))`. -/
theorem betaOne_steady_state_iff {lam F k : ℝ} (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k)
    (u₀ v₀ : ℝ) :
    IsAutocatalyticSteadyState lam F k 1 u₀ v₀ ↔
      (u₀ = 1 ∧ v₀ = 0) ∨
        (u₀ = (F + k) / lam ∧ v₀ = F / lam * ((lam - F - k) / (F + k))) := by
  have hFk : F + k ≠ 0 := by linarith
  rw [isAutocatalyticSteadyState_iff]
  simp only [autocatalyticF_apply, autocatalyticG_apply, pow_one]
  refine ⟨fun ⟨hf0, hg0⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hfac : (lam * u₀ - (F + k)) * v₀ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hu | hv0
    · right
      have hu₀ : u₀ = (F + k) / lam := by
        field_simp [hlam.ne']
        linarith
      have hv₀ : v₀ = F / lam * ((lam - F - k) / (F + k)) := by
        have hsum : F * (1 - u₀) - (F + k) * v₀ = 0 := by linarith
        rw [hu₀] at hsum
        field_simp [hlam.ne', hFk] at hsum ⊢
        linarith
      exact ⟨hu₀, hv₀⟩
    · left
      rw [hv0, mul_zero, zero_add] at hf0
      exact ⟨by linarith [(mul_eq_zero.mp hf0).resolve_left hF.ne'], hv0⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · constructor <;> · field_simp [hlam.ne', hFk]; ring

/-- Bifurcation dichotomy for nonnegative steady states at `β = 1` (`fig:bifurcation_beta1`,
`main.tex:410–418`): if `lam ≤ F + k` and `0 ≤ v₀`, then `(1, 0)` is the unique steady state; if
`F + k < lam`, the nontrivial steady state lies strictly in `(0, 1) × (0, ∞)`. -/
theorem betaOne_nonneg_steady_state_dichotomy {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) :
    (∀ u₀ v₀ : ℝ, lam ≤ F + k → 0 ≤ v₀ →
      IsAutocatalyticSteadyState lam F k 1 u₀ v₀ → u₀ = 1 ∧ v₀ = 0) ∧
    (F + k < lam →
      let u₁ := (F + k) / lam
      let v₁ := F / lam * ((lam - F - k) / (F + k))
      0 < u₁ ∧ u₁ < 1 ∧ 0 < v₁) := by
  refine ⟨fun u₀ v₀ hle hv₀ hss ↦ ?_, fun hlt ↦ ?_⟩
  · rcases (betaOne_steady_state_iff hlam hF hk u₀ v₀).mp hss with h10 | ⟨hu₀, hv₀_eq⟩
    · exact h10
    · rcases hle.lt_or_eq with hlt | heq
      · exfalso
        have hneg : F / lam * ((lam - F - k) / (F + k)) < 0 :=
          mul_neg_of_pos_of_neg (div_pos hF hlam)
            (div_neg_of_neg_of_pos (by linarith) (by linarith))
        linarith
      · constructor
        · rw [hu₀, heq, div_self (by linarith)]
        · rw [hv₀_eq, heq]
          ring
  · dsimp only
    exact ⟨div_pos (by linarith) hlam, (div_lt_one hlam).mpr hlt,
      mul_pos (div_pos hF hlam) (div_pos (by linarith) (by linarith))⟩

/-! #### Fixed Point (i): `(u₀, v₀) = (1, 0)` (`main.tex:393–398`) -/

/-- At `(1, 0)`, Turing Condition 1 holds iff `lam < 2 * F + k` (`main.tex:395`). -/
theorem turingCond1_betaOne_trivial_iff (lam F k : ℝ) :
    turingCond1 (autocatalyticJacobian lam F k 1 1 0) ↔ lam < 2 * F + k := by
  rw [turingCond1_iff, Matrix.trace_fin_two]
  simp only [autocatalyticJacobian_zero_zero, autocatalyticJacobian_one_one, pow_one, Nat.sub_self,
    pow_zero, Nat.cast_one, mul_one, mul_zero, zero_sub]
  constructor <;> intro h <;> linarith

/-- At `(1, 0)` with `0 < F`, Turing Condition 2 holds iff `lam < F + k` (`main.tex:396`). -/
theorem turingCond2_betaOne_trivial_iff {lam F k : ℝ} (hF : 0 < F) :
    turingCond2 (autocatalyticJacobian lam F k 1 1 0) ↔ lam < F + k := by
  rw [turingCond2_iff, Matrix.det_fin_two]
  simp only [autocatalyticJacobian_zero_zero, autocatalyticJacobian_zero_one,
    autocatalyticJacobian_one_zero, autocatalyticJacobian_one_one, pow_one, Nat.sub_self, pow_zero,
    Nat.cast_one, mul_zero, sub_zero, zero_sub, mul_one]
  have hdet : (-F) * (lam - (F + k)) = F * (F + k - lam) := by ring
  rw [hdet]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_pos hF (by linarith)⟩
  have hsub : 0 < F + k - lam := pos_of_mul_pos_right h hF.le
  linarith

/-- At `(1, 0)` with `0 < F`, `0 < Du`, and `0 < Dv`, Turing Condition 3 holds iff `F + k < lam`
(`main.tex:397`), contradicting Condition 2. -/
theorem turingCond3_betaOne_trivial_iff {lam F k Du Dv : ℝ}
    (hF : 0 < F) (hDu : 0 < Du) (hDv : 0 < Dv) :
    turingCond3 (autocatalyticJacobian lam F k 1 1 0) Du Dv ↔ F + k < lam := by
  rw [turingCond3_iff_vertex hDu hDv, Matrix.det_fin_two]
  simp only [autocatalyticJacobian_zero_zero, autocatalyticJacobian_zero_one,
    autocatalyticJacobian_one_zero, autocatalyticJacobian_one_one, pow_one, Nat.sub_self, pow_zero,
    Nat.cast_one, mul_zero, sub_zero, zero_sub, mul_one]
  have hdet_eq : (-F) * (lam - (F + k)) = F * (F + k - lam) := by ring
  rw [hdet_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (mul_neg_of_pos_of_neg hF (by linarith))⟩
  rcases h with ⟨hlin, _⟩ | hdet
  · by_contra hle
    push Not at hle
    have hnonpos : Dv * (-F) + Du * (lam - (F + k)) < 0 := by nlinarith
    linarith
  · have hsub : F + k - lam < 0 := neg_of_mul_neg_right hdet hF.le
    linarith

/-- Impossibility of Turing instability at the trivial steady state `(1, 0)` for `β = 1`
(`main.tex:398`). -/
theorem not_hasTuringInstability_betaOne_trivial {lam F k : ℝ} (hF : 0 < F) (Du Dv : ℝ) :
    ¬ HasTuringInstability (autocatalyticJacobian lam F k 1 1 0) Du Dv := by
  rw [hasTuringInstability_iff]
  rintro ⟨hDu, hDv, _, hc2, hc3⟩
  have hlt : lam < F + k := (turingCond2_betaOne_trivial_iff hF).mp hc2
  have hgt : F + k < lam := (turingCond3_betaOne_trivial_iff hF hDu hDv).mp hc3
  linarith

/-! #### Fixed Point (ii): `((F + k) / λ, (F / λ) * ((λ - F - k) / (F + k)))` (`main.tex:400`) -/

private lemma betaOne_nontrivial_jacobian_entries {lam F k : ℝ}
    (hlam : lam ≠ 0) (hFk : F + k ≠ 0) :
    let A :=
      autocatalyticJacobian lam F k 1 ((F + k) / lam)
        (F / lam * ((lam - F - k) / (F + k)))
    A 0 0 = -(F * lam) / (F + k) ∧ A 0 1 = -(F + k) ∧
      A 1 0 = F * ((lam - F - k) / (F + k)) ∧ A 1 1 = 0 := by
  dsimp only
  simp only [autocatalyticJacobian_zero_zero, autocatalyticJacobian_zero_one,
    autocatalyticJacobian_one_zero, autocatalyticJacobian_one_one, pow_one, Nat.sub_self, pow_zero,
    Nat.cast_one, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hlam, hFk]
    ring
  · field_simp [hlam, hFk]
  · field_simp [hlam, hFk]
  · field_simp [hlam, hFk]
    ring

/-- At the nontrivial steady state for `β = 1`, Turing Condition 1 always holds (`main.tex:402`). -/
theorem turingCond1_betaOne_nontrivial {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) :
    turingCond1
      (autocatalyticJacobian lam F k 1 ((F + k) / lam)
        (F / lam * ((lam - F - k) / (F + k)))) := by
  obtain ⟨h00, _, _, h11⟩ :=
    betaOne_nontrivial_jacobian_entries hlam.ne' (by linarith : F + k ≠ 0)
  rw [turingCond1_iff, Matrix.trace_fin_two, h00, h11, add_zero]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hF hlam)) (by linarith)

/-- At the nontrivial steady state for `β = 1`, Turing Condition 2 holds iff `F + k < lam`
(`main.tex:403`). -/
theorem turingCond2_betaOne_nontrivial_iff {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) :
    turingCond2
      (autocatalyticJacobian lam F k 1 ((F + k) / lam)
        (F / lam * ((lam - F - k) / (F + k)))) ↔
      F + k < lam := by
  have hFk : F + k ≠ 0 := by linarith
  obtain ⟨h00, h01, h10, h11⟩ := betaOne_nontrivial_jacobian_entries hlam.ne' hFk
  rw [turingCond2_iff, Matrix.det_fin_two, h00, h01, h10, h11]
  have hdet : -(F * lam) / (F + k) * 0 - -(F + k) * (F * ((lam - F - k) / (F + k))) =
      F * (lam - (F + k)) := by
    field_simp [hFk]
    ring
  rw [hdet]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_pos hF (by linarith)⟩
  have hsub : 0 < lam - (F + k) := pos_of_mul_pos_right h hF.le
  linarith

/-- At the nontrivial steady state for `β = 1`, the dispersion parabola vertex abscissa equals
`-(F * lam) / (2 * Du * (F + k))` and is strictly negative (`main.tex:404`). -/
theorem betaOne_nontrivial_vertexX_neg {lam F k Du Dv : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hDu : 0 < Du) (hDv : 0 < Dv) :
    let A :=
      autocatalyticJacobian lam F k 1 ((F + k) / lam) (F / lam * ((lam - F - k) / (F + k)))
    betaZeroVertexX (A 0 0) (A 1 1) Du Dv = -(F * lam) / (2 * Du * (F + k)) ∧
      betaZeroVertexX (A 0 0) (A 1 1) Du Dv < 0 := by
  have hFk : F + k ≠ 0 := by linarith
  obtain ⟨h00, _, _, h11⟩ := betaOne_nontrivial_jacobian_entries hlam.ne' hFk
  dsimp only
  rw [betaZeroVertexX_apply, h00, h11]
  have heq : (Dv * (-(F * lam) / (F + k)) + Du * 0) / (2 * Du * Dv) =
      -(F * lam) / (2 * Du * (F + k)) := by
    field_simp [hDu.ne', hDv.ne', hFk]
    ring
  rw [heq]
  exact ⟨rfl, div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hF hlam)) (by positivity)⟩

/-- Whenever `F + k < lam` (Condition 2), Turing Condition 3 fails at the nontrivial steady state
for `β = 1` (`main.tex:404`). -/
theorem not_turingCond3_betaOne_nontrivial_of_cond2 {lam F k Du Dv : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hDu : 0 < Du) (hDv : 0 < Dv)
    (hlt : F + k < lam) :
    ¬ turingCond3
      (autocatalyticJacobian lam F k 1 ((F + k) / lam)
        (F / lam * ((lam - F - k) / (F + k))))
      Du Dv := by
  have hFk : F + k ≠ 0 := by linarith
  obtain ⟨h00, h01, h10, h11⟩ := betaOne_nontrivial_jacobian_entries hlam.ne' hFk
  rw [turingCond3_iff_vertex hDu hDv, Matrix.det_fin_two, h00, h01, h10, h11]
  push Not
  refine ⟨fun hlin ↦ ?_, ?_⟩
  · exfalso
    have hneg : Dv * (-(F * lam) / (F + k)) + Du * 0 < 0 := by
      rw [mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg hDv
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hF hlam)) (by linarith))
    linarith
  · have hdet :
        0 ≤ -(F * lam) / (F + k) * 0 - -(F + k) * (F * ((lam - F - k) / (F + k))) := by
      have heq : -(F * lam) / (F + k) * 0 - -(F + k) * (F * ((lam - F - k) / (F + k))) =
          F * (lam - (F + k)) := by
        field_simp [hFk]
        ring
      rw [heq]
      exact mul_nonneg hF.le (by linarith)
    exact hdet

/-- Impossibility of Turing instability at the nontrivial steady state for `β = 1`
(`main.tex:405`). -/
theorem not_hasTuringInstability_betaOne_nontrivial {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (Du Dv : ℝ) :
    ¬ HasTuringInstability
      (autocatalyticJacobian lam F k 1 ((F + k) / lam)
        (F / lam * ((lam - F - k) / (F + k))))
      Du Dv := by
  rw [hasTuringInstability_iff]
  rintro ⟨hDu, hDv, _, hc2, hc3⟩
  have hlt : F + k < lam := (turingCond2_betaOne_nontrivial_iff hlam hF hk).mp hc2
  exact not_turingCond3_betaOne_nontrivial_of_cond2 hlam hF hk hDu hDv hlt hc3

/-! #### Combined `β = 1` Impossibility (`main.tex:408`) -/

/-- Global impossibility of Turing instability for the `β = 1` (`u v`) autocatalytic system at
every steady state `(u₀, v₀)` (`main.tex:408`). -/
theorem not_hasTuringInstability_betaOne {lam F k : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) {u₀ v₀ : ℝ}
    (hss : IsAutocatalyticSteadyState lam F k 1 u₀ v₀) (Du Dv : ℝ) :
    ¬ HasTuringInstability (autocatalyticJacobian lam F k 1 u₀ v₀) Du Dv := by
  rcases (betaOne_steady_state_iff hlam hF hk u₀ v₀).mp hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_hasTuringInstability_betaOne_trivial hF Du Dv
  · exact not_hasTuringInstability_betaOne_nontrivial hlam hF hk Du Dv

/-- Formulation of the `β = 1` Turing impossibility theorem in terms of
`TauCeti.PDE.IsTuringUnstable` with diffusion ratio `d = Dv / Du`. -/
theorem not_isTuringUnstable_tauCeti_betaOne {lam F k Du Dv : ℝ}
    (hlam : 0 < lam) (hF : 0 < F) (hk : 0 < k) (hDu : 0 < Du) (hDv : 0 < Dv) {u₀ v₀ : ℝ}
    (hss : IsAutocatalyticSteadyState lam F k 1 u₀ v₀) :
    ¬ TauCeti.PDE.IsTuringUnstable (autocatalyticJacobian lam F k 1 u₀ v₀) (Dv / Du) := by
  intro hT
  exact not_hasTuringInstability_betaOne hlam hF hk hss Du Dv
    ((hasTuringInstability_iff_tauCeti _ Du Dv).mpr ⟨hDu, hDv, hT⟩)

end

end Papers.arxiv_2412_13783
