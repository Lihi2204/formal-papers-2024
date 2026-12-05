module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Mielnik, Jesús Fuentes, "Conceptual
   Problems in Quantum Squeezing", arXiv:2406.06529 (v1), https://arxiv.org/abs/2406.06529v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06529.FloquetClassification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Paul Trap Mathieu Squeezing, Strutt Diagram Curves, and Physical Voltage Scaling

Formalization of Section 4 (including Figure 1 `maps.pdf`) of Bogdan Mielnik and Jesús Fuentes,
*Conceptual Problems in Quantum Squeezing* (`arXiv:2406.06529v1`,
`manuscript.tex` lines 132–175), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_06529.paulPotential`, `Papers.arxiv_2406_06529.paulPropagator`,
  `Papers.arxiv_2406_06529.paulPropagatorSL`, `Papers.arxiv_2406_06529.paulDiscriminant`:
  dimensionless Paul trap potential `β(τ) = β₀ + 2 β₁ cos τ`, asymmetry bypass on `[π / 2, 5π / 2]`
  versus Toeplitz symmetry obstruction on `[0, 2π]`, and unimodular `SL(2, ℝ)` monodromy lift.
* `Papers.arxiv_2406_06529.struttStabilitySet`, `Papers.arxiv_2406_06529.struttBoundarySet`,
  `Papers.arxiv_2406_06529.struttSqueezingSet`, `Papers.arxiv_2406_06529.strutt_partition`,
  `Papers.arxiv_2406_06529.strutt_floquetRegime_iff`,
  `Papers.arxiv_2406_06529.paulUpperOffDiagZeroSet`,
  `Papers.arxiv_2406_06529.paulLowerOffDiagZeroSet`,
  `Papers.arxiv_2406_06529.paulPureSqueezingSet`: Strutt diagram stability/threshold/squeezing
  zones, off-diagonal vanishing curves (`u 0 1 = 0` red curve and `u 1 0 = 0` blue curve in
  Figure 1), and pure `q`–`p` squeezing intersections.
* `Papers.arxiv_2406_06529.paulPropagator_zero_zero`,
  `Papers.arxiv_2406_06529.paulPropagator_one_zero`,
  `Papers.arxiv_2406_06529.paulPropagator_half_zero_classI`,
  `Papers.arxiv_2406_06529.paulPropagator_neg_one_zero_classIII`,
  `Papers.arxiv_2406_06529.paulUpperOffDiagZero_shear_and_heisenberg`,
  `Papers.arxiv_2406_06529.paulPureSqueezing_lct_and_inverted_squeezing`: analytic benchmarks on
  the `β₁ = 0` axis, lower-triangular shear squeezing along `u 0 1 = 0`, and pure/inverted LCT
  squeezing under `β₁ ↦ -β₁` and half-period shift `[3π / 2, 7π / 2]`.
* `Papers.arxiv_2406_06529.physicalPaulPotential`,
  `Papers.arxiv_2406_06529.physicalPaulODE_iff_paulODE`,
  `Papers.arxiv_2406_06529.physicalPaul_secondDeriv_iff`,
  `Papers.arxiv_2406_06529.physicalPaul_propagator_eq`,
  `Papers.arxiv_2406_06529.physicalPaul_tenfold_voltage_scaling`: physical Paul trap scaling law
  `e Φ₀ / (ω² r₀² m) = β₀`, `e Φ₁ / (ω² r₀² m) = 2 β₁` and `100`-fold voltage scaling under
  tenfold trap-radius or drive-frequency increases.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06529v1`), Section 4
  (`\label{sec:mathieu}`, lines 132–175), Figure 1 (`\label{fig:1}`, `maps.pdf`), `\eqref{eq:9}`
  (compiled Eq. (3)), and `\eqref{eq:10}` (compiled Eq. (4)).

## Formalization Notes

* In `manuscript.tex:163`, the inline expression `e Φ(t) T² / (r₀² m)` with physical period
  `T = 2π / ω` (`manuscript.tex:169`) differs by a factor `(2π)²` from the displayed scaling law
  `\eqref{eq:10}` (`e Φ₀ / (ω² r₀² m) = β₀`, `e Φ₁ / (ω² r₀² m) = 2 β₁`); `physicalPaulPotential`
  and `physicalPaulODE_iff_paulODE` formalize the exact `\eqref{eq:10}` scaling.
* In `manuscript.tex:158`, the rational parameter approximations `(4π / 13, 11π / 41)` printed for
  `u_s` do not evaluate to `diag(0.227, 4.394)` (certified in `ErrataPaulTrapBounds.lean`).
-/

public section

namespace Papers.arxiv_2406_06529

open Set Matrix MeasureTheory TauCeti ODE
open scoped MatrixGroups Matrix.Norms.Operator Topology SchwartzMap

/-! ### 1. Paul Trap Potential, Asymmetry Bypass, and Monodromy -/

section PaulTrapCurves

/-- Dimensionless Paul trap potential `β(τ) = β₀ + 2 β₁ cos τ`. -/
noncomputable def paulPotential (β₀ β₁ τ : ℝ) : ℝ :=
  β₀ + 2 * β₁ * Real.cos τ

/-- Function-level unfolding of `paulPotential`. -/
theorem paulPotential_def (β₀ β₁ : ℝ) :
    paulPotential β₀ β₁ = fun τ ↦ β₀ + 2 * β₁ * Real.cos τ := by rfl

/-- Pointwise evaluation of `paulPotential`. -/
@[simp, grind =] theorem paulPotential_apply (β₀ β₁ τ : ℝ) :
    paulPotential β₀ β₁ τ = β₀ + 2 * β₁ * Real.cos τ := by rfl

/-- Continuity of `paulPotential β₀ β₁`. -/
theorem continuous_paulPotential (β₀ β₁ : ℝ) : Continuous (paulPotential β₀ β₁) := by
  rw [paulPotential_def]; fun_prop

/-- `2π`-periodicity of `paulPotential β₀ β₁`. -/
theorem periodic_paulPotential (β₀ β₁ : ℝ) :
    Function.Periodic (paulPotential β₀ β₁) (2 * Real.pi) := fun τ ↦ by
  simp [Real.cos_add_two_pi]

/-- Asymmetry bypass on `[π / 2, 5π / 2]` (midpoint `3π / 2`): whenever `β₁ ≠ 0`, `paulPotential`
is not symmetric about `3π / 2` (since `cos (2π) = 1 ≠ -1 = cos π`). -/
theorem paulPotential_not_symm_three_pi_div_two {β₀ β₁ : ℝ} (hβ₁ : β₁ ≠ 0) :
    ¬ ∀ τ : ℝ, paulPotential β₀ β₁ (3 * Real.pi / 2 - τ) =
      paulPotential β₀ β₁ (3 * Real.pi / 2 + τ) := by
  intro hsymm
  have h := hsymm (Real.pi / 2)
  rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring,
    show 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring,
    paulPotential_apply, paulPotential_apply, Real.cos_pi, Real.cos_two_pi] at h
  apply hβ₁; linarith

/-- Contrast on `[0, 2π]` (midpoint `π`): `paulPotential β₀ β₁` is symmetric about `π`. -/
theorem paulPotential_symm_pi (β₀ β₁ τ : ℝ) :
    paulPotential β₀ β₁ (Real.pi - τ) = paulPotential β₀ β₁ (Real.pi + τ) := by
  simp [Real.cos_pi_sub, add_comm Real.pi τ, Real.cos_add_pi]

/-- On the symmetric period `[0, 2π]`, `paulPotential β₀ β₁` has a Toeplitz propagator and
cannot realize pure nontrivial `q`–`p` squeezing. -/
theorem paulPropagator_symm_interval_no_pure_squeezing (β₀ β₁ : ℝ)
    (h01 : linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁)) (2 * Real.pi) 0 0 1
      = 0)
    (h10 : linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁)) (2 * Real.pi) 0 1 0
      = 0) :
    let U := linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁)) (2 * Real.pi) 0
    U.IsToeplitz ∧ (U = 1 ∨ U = -1) := by
  have hsymm : ∀ τ, paulPotential β₀ β₁ ((0 + 2 * Real.pi) / 2 - τ) =
      paulPotential β₀ β₁ ((0 + 2 * Real.pi) / 2 + τ) := fun τ ↦ by
    simpa [zero_add, mul_div_cancel_left₀ _ two_ne_zero] using paulPotential_symm_pi β₀ β₁ τ
  exact ⟨(isToeplitz_linearPropagator_of_symm (continuous_paulPotential β₀ β₁) hsymm).1,
    (symmetric_interval_no_pure_squeezing (continuous_paulPotential β₀ β₁) hsymm h01 h10).2.1⟩

/-- The Paul trap monodromy matrix `u(5π / 2, π / 2)` over the asymmetric interval `[π / 2, 5π /
2]`. -/
noncomputable def paulPropagator (β₀ β₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
    (5 * Real.pi / 2) (Real.pi / 2)

/-- Unfolded propagator formula for `paulPropagator`. -/
theorem paulPropagator_def (β₀ β₁ : ℝ) :
    paulPropagator β₀ β₁ = linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (5 * Real.pi / 2) (Real.pi / 2) := by rfl

/-- `paulPropagator β₀ β₁` equals `hillMonodromy (paulPotential β₀ β₁) (2π) (π / 2)`. -/
theorem paulPropagator_eq_hillMonodromy (β₀ β₁ : ℝ) :
    paulPropagator β₀ β₁ = hillMonodromy (paulPotential β₀ β₁) (2 * Real.pi) (Real.pi / 2) := by
  rw [paulPropagator_def, hillMonodromy_def, monodromyOp_def,
    show Real.pi / 2 + 2 * Real.pi = 5 * Real.pi / 2 by ring]

/-- Unimodularity `(paulPropagator β₀ β₁).det = 1`. -/
theorem det_paulPropagator (β₀ β₁ : ℝ) : (paulPropagator β₀ β₁).det = 1 := by
  rw [paulPropagator_eq_hillMonodromy]
  exact det_hillMonodromy (continuous_paulPotential β₀ β₁) (2 * Real.pi) (Real.pi / 2)

/-- Canonical `SL(2, ℝ)` lift of `paulPropagator β₀ β₁`. -/
noncomputable def paulPropagatorSL (β₀ β₁ : ℝ) : SL(2, ℝ) :=
  ⟨paulPropagator β₀ β₁, det_paulPropagator β₀ β₁⟩

/-- Underlying matrix of `paulPropagatorSL`. -/
@[simp, grind =] theorem coe_paulPropagatorSL (β₀ β₁ : ℝ) :
    (paulPropagatorSL β₀ β₁ : Matrix (Fin 2) (Fin 2) ℝ) = paulPropagator β₀ β₁ := by rfl

/-- Hill discriminant `Γ(β₀, β₁)` of the Paul potential over period `2π`. -/
noncomputable def paulDiscriminant (β₀ β₁ : ℝ) : ℝ :=
  hillDiscriminantOf (paulPotential β₀ β₁) (2 * Real.pi)

/-- Unfolded formula for `paulDiscriminant`. -/
theorem paulDiscriminant_def (β₀ β₁ : ℝ) :
    paulDiscriminant β₀ β₁ = hillDiscriminantOf (paulPotential β₀ β₁) (2 * Real.pi) := by rfl

/-- Trace of `paulPropagator β₀ β₁` equals `paulDiscriminant β₀ β₁`. -/
theorem trace_paulPropagator_eq (β₀ β₁ : ℝ) :
    (paulPropagator β₀ β₁).trace = paulDiscriminant β₀ β₁ := by
  rw [paulPropagator_eq_hillMonodromy, paulDiscriminant_def]
  exact trace_hillMonodromy_eq (continuous_paulPotential β₀ β₁)
    (periodic_paulPotential β₀ β₁) (Real.pi / 2)

/-- Strutt elliptic stability domain `{ (β₀, β₁) | |Tr u| < 2 }` (Floquet Class I). -/
def struttStabilitySet : Set (ℝ × ℝ) := {p | |(paulPropagator p.1 p.2).trace| < 2}

/-- Strutt hyperbolic squeezing domain `{ (β₀, β₁) | 2 < |Tr u| }` (Floquet Class III). -/
def struttSqueezingSet : Set (ℝ × ℝ) := {p | 2 < |(paulPropagator p.1 p.2).trace|}

/-- Strutt parabolic stability threshold `{ (β₀, β₁) | |Tr u| = 2 }` (Floquet Class II). -/
def struttBoundarySet : Set (ℝ × ℝ) := {p | |(paulPropagator p.1 p.2).trace| = 2}

/-- Upper-right off-diagonal vanishing locus `{ (β₀, β₁) | u 0 1 = 0 }` of `paulPropagator`. -/
def paulUpperOffDiagZeroSet : Set (ℝ × ℝ) := {p | (paulPropagator p.1 p.2) 0 1 = 0}

/-- Lower-left off-diagonal vanishing locus `{ (β₀, β₁) | u 1 0 = 0 }` of `paulPropagator`. -/
def paulLowerOffDiagZeroSet : Set (ℝ × ℝ) := {p | (paulPropagator p.1 p.2) 1 0 = 0}

/-- Pure `q`–`p` squeezing intersection `paulUpperOffDiagZeroSet ∩ paulLowerOffDiagZeroSet` where
both off-diagonal entries of `paulPropagator` vanish. -/
def paulPureSqueezingSet : Set (ℝ × ℝ) := paulUpperOffDiagZeroSet ∩ paulLowerOffDiagZeroSet

@[simp, grind =] theorem mem_struttStabilitySet_iff (p : ℝ × ℝ) :
    p ∈ struttStabilitySet ↔ |(paulPropagator p.1 p.2).trace| < 2 := by rfl

@[simp, grind =] theorem mem_struttSqueezingSet_iff (p : ℝ × ℝ) :
    p ∈ struttSqueezingSet ↔ 2 < |(paulPropagator p.1 p.2).trace| := by rfl

@[simp, grind =] theorem mem_struttBoundarySet_iff (p : ℝ × ℝ) :
    p ∈ struttBoundarySet ↔ |(paulPropagator p.1 p.2).trace| = 2 := by rfl

@[simp, grind =] theorem mem_paulUpperOffDiagZeroSet_iff (p : ℝ × ℝ) :
    p ∈ paulUpperOffDiagZeroSet ↔ (paulPropagator p.1 p.2) 0 1 = 0 := by rfl

@[simp, grind =] theorem mem_paulLowerOffDiagZeroSet_iff (p : ℝ × ℝ) :
    p ∈ paulLowerOffDiagZeroSet ↔ (paulPropagator p.1 p.2) 1 0 = 0 := by rfl

@[simp, grind =] theorem mem_paulPureSqueezingSet_iff (p : ℝ × ℝ) :
    p ∈ paulPureSqueezingSet ↔
      (paulPropagator p.1 p.2) 0 1 = 0 ∧ (paulPropagator p.1 p.2) 1 0 = 0 := by rfl

/-- The three Strutt zones partition the parameter plane `ℝ × ℝ`. -/
theorem strutt_partition :
    struttStabilitySet ∪ struttBoundarySet ∪ struttSqueezingSet = Set.univ := by
  ext p
  rcases lt_trichotomy |(paulPropagator p.1 p.2).trace| 2 with h | h | h <;> simp [h]

/-- Exact correspondence between the three Strutt diagram parameter sets and `FloquetRegime` of
`paulDiscriminant β₀ β₁`. -/
theorem strutt_floquetRegime_iff (β₀ β₁ : ℝ) :
    ((β₀, β₁) ∈ struttStabilitySet ↔ floquetRegime (paulDiscriminant β₀ β₁) = .classI) ∧
      ((β₀, β₁) ∈ struttBoundarySet ↔ floquetRegime (paulDiscriminant β₀ β₁) = .classII) ∧
      ((β₀, β₁) ∈ struttSqueezingSet ↔ floquetRegime (paulDiscriminant β₀ β₁) = .classIII) := by
  simp [trace_paulPropagator_eq]

/-- Along `paulUpperOffDiagZeroSet` (`u 0 1 = 0`), `paulPropagator β₀ β₁` is lower-triangular with
diagonal `(λ, λ⁻¹)` (`λ = u 0 0 ≠ 0`), squeezing position `Q ↦ λ Q` while shearing momentum to
`u 1 0 • Q + λ⁻¹ • P` on Schwartz vectors. -/
theorem paulUpperOffDiagZero_shear_and_heisenberg {β₀ β₁ : ℝ}
    (hred : (β₀, β₁) ∈ paulUpperOffDiagZeroSet) :
    let U := paulPropagator β₀ β₁
    let lam := U 0 0
    lam ≠ 0 ∧ U 0 1 = 0 ∧ U 1 1 = lam⁻¹ ∧
      (∀ f : 𝓢(ℝ, ℂ),
        let W := lct1DLIE (paulPropagatorSL β₀ β₁)
        W.symm (positionOp ⟨W (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain _ f⟩) =
            (lam : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∧
          W.symm (momentumOp ⟨W (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain _ f⟩) =
            (U 1 0 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ +
              (lam⁻¹ : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) := by
  intro U lam
  have h01 : U 0 1 = 0 := hred
  have hdet : U.det = 1 := det_paulPropagator β₀ β₁
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  have hlam_ne : lam ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : U 1 1 = lam⁻¹ := eq_inv_of_mul_eq_one_right hdet
  refine ⟨hlam_ne, h01, h11, fun f ↦ ⟨?_, ?_⟩⟩
  · rw [lct1DLIE_symm_positionOp_lct1DLIE_toLp, coe_paulPropagatorSL]
    change (lam : ℂ) • _ + (U 0 1 : ℂ) • _ = _
    rw [h01]; simp
  · rw [lct1DLIE_symm_momentumOp_lct1DLIE_toLp, coe_paulPropagatorSL]
    change (U 1 0 : ℂ) • _ + (U 1 1 : ℂ) • _ = _
    rw [h11, Complex.ofReal_inv]

/-! ### 2. Analytic Benchmarks and Inverted Squeezing -/

/-- Free-particle benchmark `(β₀, β₁) = (0, 0)`: `paulPropagator 0 0` is the upper-triangular drift
matrix `![![1, 2π], ![0, 1]]`, lying on `struttBoundarySet ∩ paulLowerOffDiagZeroSet` while
`(0, 0) ∉ paulUpperOffDiagZeroSet`. -/
theorem paulPropagator_zero_zero :
    (paulPropagator 0 0) 0 0 = 1 ∧ (paulPropagator 0 0) 0 1 = 2 * Real.pi ∧
      (paulPropagator 0 0) 1 0 = 0 ∧ (paulPropagator 0 0) 1 1 = 1 ∧
      (0, 0) ∈ struttBoundarySet ∩ paulLowerOffDiagZeroSet ∧
      (0, 0) ∉ paulUpperOffDiagZeroSet := by
  have hpot : paulPotential 0 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [paulPotential]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.hillCompanionMatrix (fun _ ↦ (0 : ℝ)) 0
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (τ - Real.pi / 2) • K
  have hY_s : Y (Real.pi / 2) = 1 := by simp [Y]
  have hY_deriv : ∀ τ,
      HasDerivAt Y (Matrix.hillCompanionMatrix (fun _ ↦ (0 : ℝ)) τ * Y τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r ↦ r - Real.pi / 2) 1 τ := (hasDerivAt_id τ).sub_const _
    refine ((hasDerivAt_const τ (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      (hlin.smul_const K)).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, K, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : paulPropagator 0 0 = Y (5 * Real.pi / 2) := by
    have heq := eq_linearPropagator_mul (Matrix.continuous_hillCompanionMatrix continuous_const)
      hY_deriv (5 * Real.pi / 2) (Real.pi / 2)
    rw [hY_s, Matrix.mul_one] at heq
    rw [paulPropagator_def, hpot, ← heq]
  have h00 : (paulPropagator 0 0) 0 0 = 1 := by simp [hU, Y, K]
  have h01 : (paulPropagator 0 0) 0 1 = 2 * Real.pi := by simp [hU, Y, K]; ring
  have h10 : (paulPropagator 0 0) 1 0 = 0 := by simp [hU, Y, K]
  have h11 : (paulPropagator 0 0) 1 1 = 1 := by simp [hU, Y, K]
  refine ⟨h00, h01, h10, h11, ⟨?_, h10⟩, ?_⟩
  · rw [mem_struttBoundarySet_iff, Matrix.trace_fin_two, h00, h11]; norm_num
  · rw [mem_paulUpperOffDiagZeroSet_iff, h01]; positivity

/-- Explicit harmonic oscillator propagator for `q'' + κ² q = 0` over time span `Δ`. -/
noncomputable def constOscPropagator (κ Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos (κ * Δ) else Real.sin (κ * Δ) / κ)
    else (if j = 0 then -(κ * Real.sin (κ * Δ)) else Real.cos (κ * Δ))

/-- Explicit hyperbolic propagator for `q'' - κ² q = 0` over time span `Δ`. -/
noncomputable def constHypPropagator (κ Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cosh (κ * Δ) else Real.sinh (κ * Δ) / κ)
    else (if j = 0 then κ * Real.sinh (κ * Δ) else Real.cosh (κ * Δ))

/-- Exact constant-potential propagator for `q'' + β₀ q = 0` with `0 < β₀`. -/
theorem linearPropagator_hillCompanionMatrix_const_pos {β₀ : ℝ} (hβ₀ : 0 < β₀) (t s : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix (fun _ ↦ β₀)) t s =
      constOscPropagator (Real.sqrt β₀) (t - s) := by
  set κ := Real.sqrt β₀
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hβ₀
  have hκ_sq : κ ^ 2 = β₀ := Real.sq_sqrt hβ₀.le
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.hillCompanionMatrix (fun _ ↦ β₀) 0
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ Real.cos (κ * (τ - s)) • 1 + (Real.sin (κ * (τ - s)) / κ) • K
  have hY_eq (τ : ℝ) : Y τ = constOscPropagator κ (τ - s) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, K, constOscPropagator, ← hκ_sq]
    field_simp [hκ_pos.ne']
  have hY_s : Y s = 1 := by simp [Y]
  have hY_deriv : ∀ τ, HasDerivAt Y (Matrix.hillCompanionMatrix (fun _ ↦ β₀) τ * Y τ) τ := by
    intro τ
    have hlin : HasDerivAt (fun r ↦ κ * (r - s)) κ τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul κ
    refine (((hlin.cos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((hlin.sin.div_const κ).smul_const K))).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, K, Matrix.mul_apply, Fin.sum_univ_two, hκ_pos.ne', ← hκ_sq] <;>
      field_simp [hκ_pos.ne']
  have heq := eq_linearPropagator_mul (Matrix.continuous_hillCompanionMatrix continuous_const)
    hY_deriv t s
  rw [hY_s, Matrix.mul_one, hY_eq] at heq
  exact heq.symm

/-- Explicit Paul propagator on the `β₁ = 0` axis for `0 < β₀`. -/
theorem paulPropagator_zero_right {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    paulPropagator β₀ 0 = constOscPropagator (Real.sqrt β₀) (2 * Real.pi) := by
  have hpot : paulPotential β₀ 0 = fun _ ↦ β₀ := funext fun τ ↦ by simp [paulPotential]
  rw [paulPropagator_def, hpot, linearPropagator_hillCompanionMatrix_const_pos hβ₀,
    show 5 * Real.pi / 2 - Real.pi / 2 = 2 * Real.pi by ring]

/-- At `(β₀, β₁) = (1, 0)`, `paulPropagator 1 0 = 1` with trace `2`, lying on the Strutt parabolic
boundary and on both off-diagonal vanishing loci. -/
theorem paulPropagator_one_zero :
    paulPropagator 1 0 = 1 ∧ (paulPropagator 1 0).trace = 2 ∧
      (1, 0) ∈ struttBoundarySet ∩ paulPureSqueezingSet := by
  have hU : paulPropagator 1 0 = 1 := by
    rw [paulPropagator_zero_right zero_lt_one, Real.sqrt_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [constOscPropagator]
  exact ⟨hU, by simp [hU], by simp [hU]⟩

/-- At `(β₀, β₁) = (1 / 2, 0)`, `paulPropagator` has trace `2 cos (π √2)` and lies in
`struttStabilitySet`. -/
theorem paulPropagator_half_zero_classI :
    (paulPropagator (1 / 2) 0).trace = 2 * Real.cos (Real.pi * Real.sqrt 2) ∧
      (1 / 2, 0) ∈ struttStabilitySet := by
  have hU := paulPropagator_zero_right (by norm_num : (0 : ℝ) < 1 / 2)
  have harg : Real.sqrt (1 / 2) * (2 * Real.pi) = Real.pi * Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc (1 / Real.sqrt 2) * (2 * Real.pi)
        = (1 / Real.sqrt 2) * ((Real.sqrt 2 * Real.sqrt 2) * Real.pi) := by rw [h2]
      _ = Real.pi * Real.sqrt 2 := by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have htr : (paulPropagator (1 / 2) 0).trace = 2 * Real.cos (Real.pi * Real.sqrt 2) := by
    rw [hU, Matrix.trace_fin_two]
    simp only [constOscPropagator, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [harg]; ring
  refine ⟨htr, ?_⟩
  rw [mem_struttStabilitySet_iff, htr, abs_mul, abs_of_pos two_pos]
  have hsqrt_lo : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_hi : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdiff_pos : 0 < Real.pi * Real.sqrt 2 - Real.pi := by nlinarith [Real.pi_pos]
  have hdiff_lt : Real.pi * Real.sqrt 2 - Real.pi < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (Real.pi * Real.sqrt 2 - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hdiff_lt⟩
  have hcos_lt : Real.cos (Real.pi * Real.sqrt 2 - Real.pi) < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hdiff_pos.le, by linarith [Real.pi_pos]⟩ hdiff_pos
  rw [show Real.cos (Real.pi * Real.sqrt 2) = -Real.cos (Real.pi * Real.sqrt 2 - Real.pi) by
    rw [Real.cos_sub_pi, neg_neg], abs_neg, abs_of_pos hcos_pos]
  linarith

/-- At `(β₀, β₁) = (-1, 0)`, `paulPropagator (-1) 0` has trace `2 cosh (2π) > 2`, witnessing
`struttSqueezingSet` on the `β₁ = 0` axis. -/
theorem paulPropagator_neg_one_zero_classIII :
    (paulPropagator (-1) 0).trace = 2 * Real.cosh (2 * Real.pi) ∧
      (-1, 0) ∈ struttSqueezingSet := by
  have hpot : paulPotential (-1) 0 = fun _ ↦ -1 := funext fun τ ↦ by simp [paulPotential]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.hillCompanionMatrix (fun _ ↦ (-1 : ℝ)) 0
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ Real.cosh (τ - Real.pi / 2) • 1 + Real.sinh (τ - Real.pi / 2) • K
  have hY_eq (τ : ℝ) : Y τ = constHypPropagator 1 (τ - Real.pi / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, K, constHypPropagator]
  have hY_s : Y (Real.pi / 2) = 1 := by simp [Y]
  have hY_deriv : ∀ τ,
      HasDerivAt Y (Matrix.hillCompanionMatrix (fun _ ↦ (-1 : ℝ)) τ * Y τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r ↦ r - Real.pi / 2) 1 τ := (hasDerivAt_id τ).sub_const _
    refine (((hlin.cosh.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      (hlin.sinh.smul_const K))).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, K, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : paulPropagator (-1) 0 = constHypPropagator 1 (2 * Real.pi) := by
    have heq := eq_linearPropagator_mul (Matrix.continuous_hillCompanionMatrix continuous_const)
      hY_deriv (5 * Real.pi / 2) (Real.pi / 2)
    rw [hY_s, Matrix.mul_one, hY_eq] at heq
    rw [paulPropagator_def, hpot, ← heq, show 5 * Real.pi / 2 - Real.pi / 2 = 2 * Real.pi by ring]
  have htr : (paulPropagator (-1) 0).trace = 2 * Real.cosh (2 * Real.pi) := by
    rw [hU, Matrix.trace_fin_two]; simp [constHypPropagator]; ring
  refine ⟨htr, ?_⟩
  rw [mem_struttSqueezingSet_iff, htr, abs_of_pos (by positivity)]
  linarith [Real.one_lt_cosh.mpr (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- Time-reversal symmetry under `β₁ ↦ -β₁`: `paulPropagator β₀ (-β₁)` swaps the diagonal entries
of `paulPropagator β₀ β₁` while preserving `u 0 1`, `u 1 0`, and the trace. -/
theorem paulPropagator_neg_right (β₀ β₁ : ℝ) :
    let U := paulPropagator β₀ β₁
    paulPropagator β₀ (-β₁) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then U 1 1 else U 0 1)
      else (if j = 0 then U 1 0 else U 0 0) := by
  intro U
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  have hR_sq : R * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply]
  have hA := Matrix.continuous_hillCompanionMatrix (continuous_paulPotential β₀ β₁)
  have hA_neg := Matrix.continuous_hillCompanionMatrix (continuous_paulPotential β₀ (-β₁))
  let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    R * linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (3 * Real.pi - s) (5 * Real.pi / 2) * R
  have hZ_start : Z (Real.pi / 2) = 1 := by
    dsimp only [Z]; rw [show 3 * Real.pi - Real.pi / 2 = 5 * Real.pi / 2 by ring,
      linearPropagator_self hA, Matrix.mul_one, hR_sq]
  have hZ_deriv : ∀ s,
      HasDerivAt Z (Matrix.hillCompanionMatrix (paulPotential β₀ (-β₁)) s * Z s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ 3 * Real.pi - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (3 * Real.pi)
    have hcomp := (hasDerivAt_linearPropagator_left hA
      (3 * Real.pi - s) (5 * Real.pi / 2)).scomp s hlin
    refine (((hasDerivAt_const s R).mul hcomp).mul (hasDerivAt_const s R)).congr_deriv ?_
    have hconj : R * (-Matrix.hillCompanionMatrix (paulPotential β₀ β₁) (3 * Real.pi - s)) * R =
        Matrix.hillCompanionMatrix (paulPotential β₀ (-β₁)) s := by
      have hcos : Real.cos (3 * Real.pi - s) = -Real.cos s := by
        rw [show 3 * Real.pi - s = (Real.pi - s) + 2 * Real.pi by ring, Real.cos_add_two_pi,
          Real.cos_pi_sub]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two, paulPotential_apply, hcos]
    rw [← hconj]
    simp only [Z, zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_one_smul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R, hR_sq, Matrix.one_mul]
  have heq := eq_linearPropagator_mul hA_neg hZ_deriv (5 * Real.pi / 2) (Real.pi / 2)
  rw [hZ_start, Matrix.mul_one, ← paulPropagator_def] at heq
  have hU_inv : U * linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (Real.pi / 2) (5 * Real.pi / 2) = 1 :=
    linearPropagator_mul_swap hA (5 * Real.pi / 2) (Real.pi / 2)
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then U 1 1 else -U 0 1)
    else (if j = 0 then -U 1 0 else U 0 0)
  have hdet : U.det = 1 := det_paulPropagator β₀ β₁
  rw [Matrix.det_fin_two] at hdet
  have hVU : V * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hinv_mat : linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (Real.pi / 2) (5 * Real.pi / 2) = V := by
    rw [← Matrix.one_mul (linearPropagator _ _ _), ← hVU, Matrix.mul_assoc, hU_inv,
      Matrix.mul_one]
  rw [← heq]; dsimp only [Z]
  rw [show 3 * Real.pi - 5 * Real.pi / 2 = Real.pi / 2 by ring, hinv_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [R, V, Matrix.mul_apply, Fin.sum_univ_two]

/-- Shifting the integration interval by a half-period `π` from `[π / 2, 5π / 2]` to
`[3π / 2, 7π / 2]` negates `β₁`, giving `paulPropagator β₀ (-β₁)`. -/
theorem paulPropagator_halfPeriod_shift (β₀ β₁ : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (7 * Real.pi / 2) (3 * Real.pi / 2) = paulPropagator β₀ (-β₁) := by
  have hA := Matrix.continuous_hillCompanionMatrix (continuous_paulPotential β₀ β₁)
  have hA_neg := Matrix.continuous_hillCompanionMatrix (continuous_paulPotential β₀ (-β₁))
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (s + Real.pi) (3 * Real.pi / 2)
  have hY_start : Y (Real.pi / 2) = 1 := by
    dsimp only [Y]
    rw [show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring, linearPropagator_self hA]
  have hY_deriv : ∀ s,
      HasDerivAt Y (Matrix.hillCompanionMatrix (paulPotential β₀ (-β₁)) s * Y s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ r + Real.pi) 1 s := by
      simpa using (hasDerivAt_id s).add_const Real.pi
    refine ((hasDerivAt_linearPropagator_left hA
      (s + Real.pi) (3 * Real.pi / 2)).scomp s hlin).congr_deriv ?_
    have hmat : Matrix.hillCompanionMatrix (paulPotential β₀ β₁) (s + Real.pi) =
        Matrix.hillCompanionMatrix (paulPotential β₀ (-β₁)) s := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [paulPotential_apply, Real.cos_add_pi]
    simpa [Y] using congrArg (· * Y s) hmat
  have heq := eq_linearPropagator_mul hA_neg hY_deriv (5 * Real.pi / 2) (Real.pi / 2)
  rw [hY_start, Matrix.mul_one, ← paulPropagator_def] at heq
  simpa [Y, show 5 * Real.pi / 2 + Real.pi = 7 * Real.pi / 2 by ring] using heq

/-- Symmetry of the Strutt sets and off-diagonal vanishing loci under `β₁ ↦ -β₁`. -/
theorem strutt_and_curves_neg_symm (β₀ β₁ : ℝ) :
    ((β₀, -β₁) ∈ struttStabilitySet ↔ (β₀, β₁) ∈ struttStabilitySet) ∧
    ((β₀, -β₁) ∈ struttSqueezingSet ↔ (β₀, β₁) ∈ struttSqueezingSet) ∧
    ((β₀, -β₁) ∈ paulUpperOffDiagZeroSet ↔ (β₀, β₁) ∈ paulUpperOffDiagZeroSet) ∧
    ((β₀, -β₁) ∈ paulLowerOffDiagZeroSet ↔ (β₀, β₁) ∈ paulLowerOffDiagZeroSet) := by
  have hneg := paulPropagator_neg_right β₀ β₁
  have htr : (paulPropagator β₀ (-β₁)).trace = (paulPropagator β₀ β₁).trace := by
    rw [hneg, Matrix.trace_fin_two, Matrix.trace_fin_two]; simp [add_comm]
  have h01 : (paulPropagator β₀ (-β₁)) 0 1 = (paulPropagator β₀ β₁) 0 1 := by rw [hneg]; simp
  have h10 : (paulPropagator β₀ (-β₁)) 1 0 = (paulPropagator β₀ β₁) 1 0 := by rw [hneg]; simp
  simp [htr, h01, h10]

/-- Pure squeezing LCT action and inverted squeezing: at any intersection `(β₀, β₁) ∈
paulPureSqueezingSet` with `λ = (paulPropagator β₀ β₁) 0 0`, the propagator is `diag(λ, λ⁻¹)`,
both `(β₀, -β₁)` and the shifted interval `[3π / 2, 7π / 2]` give `diag(λ⁻¹, λ)`, and `lct1DLIE`
acts on `(Q, P)` by `(λ Q, λ⁻¹ P)` (and inversely `(λ⁻¹ Q, λ P)` for `(β₀, -β₁)`). -/
theorem paulPureSqueezing_lct_and_inverted_squeezing {β₀ β₁ : ℝ}
    (hpure : (β₀, β₁) ∈ paulPureSqueezingSet) :
    let lam := (paulPropagator β₀ β₁) 0 0
    lam ≠ 0 ∧
      paulPropagator β₀ β₁ = Matrix.diagonal ![lam, lam⁻¹] ∧
      paulPropagator β₀ (-β₁) = Matrix.diagonal ![lam⁻¹, lam] ∧
      linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
        (7 * Real.pi / 2) (3 * Real.pi / 2) = Matrix.diagonal ![lam⁻¹, lam] ∧
      (∀ f : 𝓢(ℝ, ℂ),
        let U := lct1DLIE (paulPropagatorSL β₀ β₁)
        U.symm (positionOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain _ f⟩) =
            (lam : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∧
          U.symm (momentumOp ⟨U (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain _ f⟩) =
            (lam⁻¹ : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) ∧
      (∀ f : 𝓢(ℝ, ℂ),
        let V := lct1DLIE (paulPropagatorSL β₀ (-β₁))
        V.symm (positionOp ⟨V (f.toLp 2), lct1DLIE_toLp_mem_positionOp_domain _ f⟩) =
            (lam⁻¹ : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∧
          V.symm (momentumOp ⟨V (f.toLp 2), lct1DLIE_toLp_mem_momentumOp_domain _ f⟩) =
            (lam : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) ∧
      (∀ hlam : 0 < lam, ∀ f : 𝓢(ℝ, ℂ),
        lct1DSchwartz (paulPropagatorSL β₀ β₁) f = scaleCLE lam hlam.ne' f) := by
  intro lam
  obtain ⟨h01, h10⟩ := (mem_paulPureSqueezingSet_iff (β₀, β₁)).mp hpure
  have hdet := det_paulPropagator β₀ β₁
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
  have hlam_ne : lam ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : (paulPropagator β₀ β₁) 1 1 = lam⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hU_diag : paulPropagator β₀ β₁ = Matrix.diagonal ![lam, lam⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, lam]
  have hV_diag : paulPropagator β₀ (-β₁) = Matrix.diagonal ![lam⁻¹, lam] := by
    rw [paulPropagator_neg_right β₀ β₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, lam]
  have hshift_diag : linearPropagator (Matrix.hillCompanionMatrix (paulPotential β₀ β₁))
      (7 * Real.pi / 2) (3 * Real.pi / 2) = Matrix.diagonal ![lam⁻¹, lam] := by
    rw [paulPropagator_halfPeriod_shift, hV_diag]
  refine ⟨hlam_ne, hU_diag, hV_diag, hshift_diag, fun f ↦ ⟨?_, ?_⟩, fun f ↦ ⟨?_, ?_⟩,
    fun hlam f ↦ ?_⟩
  · rw [lct1DLIE_symm_positionOp_lct1DLIE_toLp, coe_paulPropagatorSL, hU_diag]; simp
  · rw [lct1DLIE_symm_momentumOp_lct1DLIE_toLp, coe_paulPropagatorSL, hU_diag]; simp
  · rw [lct1DLIE_symm_positionOp_lct1DLIE_toLp, coe_paulPropagatorSL, hV_diag]; simp
  · rw [lct1DLIE_symm_momentumOp_lct1DLIE_toLp, coe_paulPropagatorSL, hV_diag]; simp
  · have hpos : 0 < (paulPropagatorSL β₀ β₁) 1 1 := by
      change 0 < (paulPropagator β₀ β₁) 1 1; rw [h11]; exact inv_pos.mpr hlam
    simpa [coe_paulPropagatorSL, h11] using
      lct1DSchwartz_scale_of_pos (A := paulPropagatorSL β₀ β₁) h01 h10 hpos f

end PaulTrapCurves

/-! ### 3. Physical Units and Quadratic Voltage Scaling -/

section PhysicalScaling

/-- Physical Paul trap squared-frequency coefficient `e (Φ₀ + Φ₁ cos (ω t)) / (r₀² m)` appearing
in `x''(t) + (e Φ(t) / (r₀² m)) x(t) = 0`. -/
noncomputable def physicalPaulPotential (e Φ₀ Φ₁ r₀ m ω t : ℝ) : ℝ :=
  e * (Φ₀ + Φ₁ * Real.cos (ω * t)) / (r₀ ^ 2 * m)

/-- Unfolded formula for `physicalPaulPotential`. -/
theorem physicalPaulPotential_def (e Φ₀ Φ₁ r₀ m ω : ℝ) :
    physicalPaulPotential e Φ₀ Φ₁ r₀ m ω =
      fun t ↦ e * (Φ₀ + Φ₁ * Real.cos (ω * t)) / (r₀ ^ 2 * m) := by rfl

/-- Pointwise evaluation of `physicalPaulPotential`. -/
@[simp, grind =] theorem physicalPaulPotential_apply (e Φ₀ Φ₁ r₀ m ω t : ℝ) :
    physicalPaulPotential e Φ₀ Φ₁ r₀ m ω t =
      e * (Φ₀ + Φ₁ * Real.cos (ω * t)) / (r₀ ^ 2 * m) := by rfl

/-- Continuity of `physicalPaulPotential`. -/
theorem continuous_physicalPaulPotential (e Φ₀ Φ₁ r₀ m ω : ℝ) :
    Continuous (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω) := by
  rw [physicalPaulPotential_def]; fun_prop

/-- Dimensionless rescaling identity: for `ω ≠ 0`, `r₀ ≠ 0`, and `m ≠ 0`, setting
`β₀ = e Φ₀ / (ω² r₀² m)` and `β₁ = e Φ₁ / (2 ω² r₀² m)` (so `2 β₁ = e Φ₁ / (ω² r₀² m)`), we have
`physicalPaulPotential e Φ₀ Φ₁ r₀ m ω (τ / ω) / ω² = paulPotential β₀ β₁ τ`. -/
theorem physicalPaulPotential_rescale {e Φ₀ Φ₁ r₀ m ω : ℝ}
    (hω : ω ≠ 0) (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) (τ : ℝ) :
    physicalPaulPotential e Φ₀ Φ₁ r₀ m ω (τ / ω) / ω ^ 2 =
      paulPotential (e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m)) (e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) τ := by
  rw [physicalPaulPotential_apply, paulPotential_apply, mul_div_cancel₀ _ hω]
  field_simp

/-- Exact first-order ODE rescaling equivalence between physical time `t` and dimensionless time
`τ = ω t` (`x(t) = q(ω t)`, `v(t) = ω p(ω t)`) for nonzero `ω`, `r₀`, and `m`. -/
theorem physicalPaulODE_iff_paulODE {e Φ₀ Φ₁ r₀ m ω : ℝ}
    (hω : ω ≠ 0) (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) (x v : ℝ → ℝ) :
    (∀ t : ℝ, HasDerivAt x (v t) t ∧
        HasDerivAt v (-physicalPaulPotential e Φ₀ Φ₁ r₀ m ω t * x t) t) ↔
      (∀ τ : ℝ, HasDerivAt (fun s ↦ x (s / ω)) (v (τ / ω) / ω) τ ∧
        HasDerivAt (fun s ↦ v (s / ω) / ω)
          (-paulPotential (e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m))
            (e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) τ * x (τ / ω)) τ) := by
  constructor
  · intro hphys τ
    have hdiv : HasDerivAt (fun s ↦ s / ω) ω⁻¹ τ := by
      simpa using (hasDerivAt_id τ).div_const ω
    obtain ⟨hx, hv⟩ := hphys (τ / ω)
    refine ⟨(hx.comp τ hdiv).congr_deriv (by ring),
      ((hv.comp τ hdiv).div_const ω).congr_deriv (by
        rw [← physicalPaulPotential_rescale hω hr₀ hm τ]; ring)⟩
  · intro hdim t
    have hmul : HasDerivAt (fun r ↦ ω * r) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    obtain ⟨hq, hp⟩ := hdim (ω * t)
    have hq' : HasDerivAt x (v (ω * t / ω) / ω * ω) t :=
      (hq.comp t hmul).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        show x r = x (ω * r / ω) by rw [mul_div_cancel_left₀ r hω])
    have hq'' : HasDerivAt x (v t) t :=
      hq'.congr_deriv (by rw [mul_div_cancel_left₀ t hω, div_mul_cancel₀ _ hω])
    have hp' : HasDerivAt v (-paulPotential (e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m))
        (e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) (ω * t) * x (ω * t / ω) * ω * ω) t := by
      have hp0 := ((hp.comp t hmul).const_mul ω).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ show v r = ω * (v (ω * r / ω) / ω) by
          rw [mul_div_cancel_left₀ r hω, mul_div_cancel₀ _ hω])
      exact hp0.congr_deriv (by ring)
    have hp'' : HasDerivAt v (-physicalPaulPotential e Φ₀ Φ₁ r₀ m ω t * x t) t :=
      hp'.congr_deriv (by
        rw [← physicalPaulPotential_rescale hω hr₀ hm (ω * t), mul_div_cancel_left₀ t hω]
        field_simp)
    exact ⟨hq'', hp''⟩

/-- Pure second-order ODE rescaling equivalence using `deriv` under `τ = ω t` for nonzero `ω`,
`r₀`, and `m`. -/
theorem physicalPaul_secondDeriv_iff {e Φ₀ Φ₁ r₀ m ω : ℝ}
    (hω : ω ≠ 0) (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) (x : ℝ → ℝ) :
    (∀ t : ℝ, HasDerivAt x (deriv x t) t ∧
        HasDerivAt (deriv x) (-physicalPaulPotential e Φ₀ Φ₁ r₀ m ω t * x t) t) ↔
      (∀ τ : ℝ, HasDerivAt (fun s ↦ x (s / ω)) (deriv (fun s ↦ x (s / ω)) τ) τ ∧
        HasDerivAt (deriv (fun s ↦ x (s / ω)))
          (-paulPotential (e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m))
            (e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) τ * x (τ / ω)) τ) := by
  have heq := physicalPaulODE_iff_paulODE (e := e) (Φ₀ := Φ₀) (Φ₁ := Φ₁)
    hω hr₀ hm x (deriv x)
  constructor
  · intro hphys
    have hdim := heq.mp hphys
    have hd_eq : deriv (fun s ↦ x (s / ω)) = fun τ ↦ deriv x (τ / ω) / ω :=
      funext fun τ ↦ (hdim τ).1.deriv
    simpa [hd_eq] using hdim
  · intro hdim
    have hd_eq : ∀ τ, deriv (fun s ↦ x (s / ω)) τ = deriv x (τ / ω) / ω := fun τ ↦ by
      have hmul : HasDerivAt (fun r ↦ ω * r) ω (τ / ω) := by
        simpa using (hasDerivAt_id (τ / ω)).const_mul ω
      have hx_t : HasDerivAt x (ω * deriv (fun s ↦ x (s / ω)) τ) (τ / ω) := by
        have h1 : HasDerivAt (fun s ↦ x (s / ω)) (deriv (fun s ↦ x (s / ω)) τ) (ω * (τ / ω)) := by
          rw [mul_div_cancel₀ τ hω]; exact (hdim τ).1
        have hcomp := (h1.comp (τ / ω) hmul).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ show x r = x (ω * r / ω) by
            rw [mul_div_cancel_left₀ r hω])
        exact hcomp.congr_deriv (mul_comm _ _)
      rw [hx_t.deriv]; field_simp
    refine heq.mpr fun τ ↦ ⟨?_,
      (hdim τ).2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hd_eq s).symm)⟩
    rw [← hd_eq τ]; exact (hdim τ).1

/-- Physical-time propagator identity: for nonzero `ω`, `r₀`, and `m`, over `[π / (2ω), 5π / (2ω)]`
the physical Paul propagator equals `D(ω) * paulPropagator β₀ β₁ * D(ω)⁻¹` where `D(ω) = diag(1,
ω)`. In particular, pure squeezing `diag(λ, λ⁻¹)` is preserved identically in physical
coordinates. -/
theorem physicalPaul_propagator_eq {e Φ₀ Φ₁ r₀ m ω : ℝ}
    (hω : ω ≠ 0) (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) :
    let β₀ := e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m)
    let β₁ := e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ω]
    let Dinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ω⁻¹]
    linearPropagator (Matrix.hillCompanionMatrix (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω))
        (5 * Real.pi / (2 * ω)) (Real.pi / (2 * ω)) = D * paulPropagator β₀ β₁ * Dinv ∧
      (∀ lam : ℝ, paulPropagator β₀ β₁ = Matrix.diagonal ![lam, lam⁻¹] →
        linearPropagator (Matrix.hillCompanionMatrix (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω))
          (5 * Real.pi / (2 * ω)) (Real.pi / (2 * ω)) = Matrix.diagonal ![lam, lam⁻¹]) := by
  intro β₀ β₁ D Dinv
  have hDinv_D : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, inv_mul_cancel₀ hω]
  have hD_Dinv : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, mul_inv_cancel₀ hω]
  have hA_phys := Matrix.continuous_hillCompanionMatrix
    (continuous_physicalPaulPotential e Φ₀ Φ₁ r₀ m ω)
  have hA_dim := Matrix.continuous_hillCompanionMatrix (continuous_paulPotential β₀ β₁)
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦
    Dinv * linearPropagator (Matrix.hillCompanionMatrix (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω))
      (τ / ω) (Real.pi / (2 * ω)) * D
  have hY_start : Y (Real.pi / 2) = 1 := by
    dsimp only [Y]; rw [show (Real.pi / 2) / ω = Real.pi / (2 * ω) by ring,
      linearPropagator_self hA_phys, Matrix.mul_one, hDinv_D]
  have hY_deriv : ∀ τ,
      HasDerivAt Y (Matrix.hillCompanionMatrix (paulPotential β₀ β₁) τ * Y τ) τ := fun τ ↦ by
    have hdiv : HasDerivAt (fun s ↦ s / ω) ω⁻¹ τ := by
      simpa using (hasDerivAt_id τ).div_const ω
    have hcomp := (hasDerivAt_linearPropagator_left hA_phys
      (τ / ω) (Real.pi / (2 * ω))).scomp τ hdiv
    refine (((hasDerivAt_const τ Dinv).mul hcomp).mul (hasDerivAt_const τ D)).congr_deriv ?_
    have hconj : ω⁻¹ • (Dinv *
        Matrix.hillCompanionMatrix (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω) (τ / ω) * D) =
        Matrix.hillCompanionMatrix (paulPotential β₀ β₁) τ := by
      have hres := physicalPaulPotential_rescale (e := e) (Φ₀ := Φ₀) (Φ₁ := Φ₁) hω hr₀ hm τ
      ext i j; fin_cases i <;> fin_cases j
      · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hω]
      · simp only [D, Dinv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply, one_ne_zero, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, Matrix.hillCompanionMatrix_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        dsimp only [β₀, β₁]; rw [← hres]; ring
      · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hconj]
    simp only [Y, zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dinv, hD_Dinv, Matrix.one_mul]
  have heq := eq_linearPropagator_mul hA_dim hY_deriv (5 * Real.pi / 2) (Real.pi / 2)
  rw [hY_start, Matrix.mul_one, ← paulPropagator_def] at heq
  have hmain :
      linearPropagator (Matrix.hillCompanionMatrix (physicalPaulPotential e Φ₀ Φ₁ r₀ m ω))
        (5 * Real.pi / (2 * ω)) (Real.pi / (2 * ω)) = D * paulPropagator β₀ β₁ * Dinv := by
    rw [← heq]; simp only [Y, Matrix.mul_assoc, hD_Dinv, Matrix.mul_one]
    rw [← Matrix.mul_assoc D Dinv, hD_Dinv, Matrix.one_mul,
      show (5 * Real.pi / 2) / ω = 5 * Real.pi / (2 * ω) by ring]
  refine ⟨hmain, fun lam hdiag ↦ ?_⟩
  rw [hmain, hdiag]
  have h11 : ω * lam⁻¹ * ω⁻¹ = lam⁻¹ := by
    rw [show ω * lam⁻¹ * ω⁻¹ = lam⁻¹ * (ω * ω⁻¹) by ring, mul_inv_cancel₀ hω, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, h11]

/-- Quadratic voltage scaling law: for nonzero drive frequency `ω`, trap radius `r₀`, and particle
mass `m`, scaling either `r₀ ↦ 10 * r₀` or `ω ↦ 10 * ω` requires `100`-fold voltages
`(100 * Φ₀, 100 * Φ₁)` to preserve the dimensionless Paul parameters `(β₀, β₁)`. -/
theorem physicalPaul_tenfold_voltage_scaling {e Φ₀ Φ₁ r₀ m ω : ℝ}
    (hω : ω ≠ 0) (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) :
    (e * (100 * Φ₀) / (ω ^ 2 * (10 * r₀) ^ 2 * m) = e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m) ∧
      e * (100 * Φ₁) / (2 * ω ^ 2 * (10 * r₀) ^ 2 * m) =
        e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) ∧
    (e * (100 * Φ₀) / ((10 * ω) ^ 2 * r₀ ^ 2 * m) = e * Φ₀ / (ω ^ 2 * r₀ ^ 2 * m) ∧
      e * (100 * Φ₁) / (2 * (10 * ω) ^ 2 * r₀ ^ 2 * m) =
        e * Φ₁ / (2 * ω ^ 2 * r₀ ^ 2 * m)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp <;> ring

end PhysicalScaling

end Papers.arxiv_2406_06529

end
