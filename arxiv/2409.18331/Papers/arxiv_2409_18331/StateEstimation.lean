module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Mohammadreza Iranpour and Mohammad Rasoul Narimani, "Designing Sparse AC False Data Injection
   Attack", arXiv:2409.18331 (2024-09-26), https://arxiv.org/abs/2409.18331v1. Original paper
   copyright (c) 2024 Mohammadreza Iranpour and Mohammad Rasoul Narimani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   constraints, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.PolarPowerFlow

/-!
# Nonlinear AC State Estimation, Bad Data Detection, and Stealthy Attack Vectors

This module formalizes the nonlinear state-estimation residual calculus, residue-based Bad Data
Detection (BDD), the polar AC power-system measurement operator, the structured AC False Data
Injection (FDI) attack vector, and the scalar-norm statement discrepancy analysis for
`arXiv:2409.18331v1`:

1. **General nonlinear state estimation and BDD stealthiness**: over an arbitrary state space `X`
   and measurement group or seminormed group `Z`, we define `measurementResidual`,
   `IsBadDataDetected`, `PassesBDD`, `attackedMeasurement`, `attackedResidual`, the residual
   decomposition `r_attack = r + a - (h x_attack - h x)`, the canonical vector difference
   `stealthAttackVector h x xAttack = h xAttack - h x`, the scalar residual-difference norm
   `attackVectorNorm h x xAttack = ‖h xAttack - h x‖`, exact residual invariance iff
   `a = stealthAttackVector h x xAttack`, triangle-inequality perturbation bounds for imperfect
   injections, and the linear (DC) column-space specialization `LinearMap.range H`.
2. **Polar AC power-system measurement space and structured attack vector**: over a directed
   $\Pi$-circuit network `PiCircuitGrid Bus Branch`, `ACMeasurementSpace Bus Branch` bundles
   sending-end and receiving-end branch active/reactive power flows, nodal active/reactive power
   injections, and complex bus voltage phasors. We define `acMeasurementMap` and `acAttackVector`,
   proving that `acAttackVector` equals
   `stealthAttackVector (acMeasurementMap grid) (v, θ) (vTilde, θTilde)` if and only if the nodal
   active and reactive injection increments match the network injection changes at every bus.
3. **Statement discrepancy in the displayed attack formula**: on any scalar real measurement
   channel `h : X → ℝ`, `attackVectorNorm h x xAttack = ‖h xAttack - h x‖` coincides with
   `stealthAttackVector h x xAttack = h xAttack - h x` (and preserves the measurement residual) if
   and only if `h x ≤ h xAttack`. Whenever `h xAttack < h x` and `0 ≤ τ < 2 * (h x - h xAttack)`,
   injecting `attackVectorNorm h x xAttack` into a noiseless measurement `z = h x` strictly
   triggers `IsBadDataDetected`, instantiated on `twoBusPassiveGrid` simultaneously for PMU bus
   voltage magnitude and branch active power flow.

## Main declarations

- `Papers.arxiv_2409_18331.measurementResidual`, `Papers.arxiv_2409_18331.IsBadDataDetected`,
  `Papers.arxiv_2409_18331.PassesBDD`, `Papers.arxiv_2409_18331.attackedMeasurement`,
  `Papers.arxiv_2409_18331.attackedResidual`,
  `Papers.arxiv_2409_18331.attackedResidual_eq_residual_add_sub`.
- `Papers.arxiv_2409_18331.stealthAttackVector`, `Papers.arxiv_2409_18331.attackVectorNorm`,
  `Papers.arxiv_2409_18331.attackedResidual_stealthAttackVector`,
  `Papers.arxiv_2409_18331.attackedResidual_eq_measurementResidual_iff`,
  `Papers.arxiv_2409_18331.passesBDD_attacked_stealthAttackVector_iff`,
  `Papers.arxiv_2409_18331.isBadDataDetected_attacked_stealthAttackVector_iff`,
  `Papers.arxiv_2409_18331.stealthAttackVector_linear`,
  `Papers.arxiv_2409_18331.stealthAttackVector_linear_mem_range`,
  `Papers.arxiv_2409_18331.exists_stealthAttackVector_linear_iff_mem_range`.
- `Papers.arxiv_2409_18331.ACMeasurementSpace`, `Papers.arxiv_2409_18331.mkACMeasurement`,
  `Papers.arxiv_2409_18331.acMeasurementSpace_ext`, `Papers.arxiv_2409_18331.acMeasurementMap`,
  `Papers.arxiv_2409_18331.acAttackVector`,
  `Papers.arxiv_2409_18331.acAttackVector_eq_stealthAttackVector_iff`,
  `Papers.arxiv_2409_18331.acAttackVector_eq_stealthAttackVector_of_nodalInj`,
  `Papers.arxiv_2409_18331.attackedResidual_acAttackVector`,
  `Papers.arxiv_2409_18331.passesBDD_acAttackVector_iff`.
- `Papers.arxiv_2409_18331.attackVectorNorm_eq_stealthAttackVector_iff`,
  `Papers.arxiv_2409_18331.attackedResidual_attackVectorNorm_eq_iff`,
  `Papers.arxiv_2409_18331.isBadDataDetected_attackVectorNorm_of_lt`,
  `Papers.arxiv_2409_18331.erratum1_literal_eq1_acGrid_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.18331`):
- Section II (`\label{sec:AC design}`, lines 159–172) and Equation (1) (`\label{eq:vector a}`,
  lines 166–169): `measurementResidual`, `IsBadDataDetected`, `PassesBDD`, `attackedMeasurement`,
  `attackedResidual`, `attackedResidual_eq_residual_add_sub`, `stealthAttackVector`,
  `attackVectorNorm`, `attackedResidual_stealthAttackVector`,
  `attackedResidual_eq_measurementResidual_iff`, `norm_attackedResidual_stealthAttackVector`,
  `passesBDD_attacked_stealthAttackVector_iff`,
  `isBadDataDetected_attacked_stealthAttackVector_iff`, `stealthAttackVector_linear`,
  `stealthAttackVector_linear_mem_range`, `exists_stealthAttackVector_linear_iff_mem_range`.
- Section III (`\label{sec:sparse AC design}`, lines 189–280), Equation (3)
  (`\label{eq:non_zero_injection}`, lines 260–263), and Equation (4)
  (`\label{eq:attack_vector_final}`, lines 271–278): `ACMeasurementSpace`, `mkACMeasurement`,
  `measPFrom`, `measQFrom`, `measPTo`, `measQTo`, `measPInj`, `measQInj`, `measPhasor`,
  `acMeasurementSpace_ext`, `acMeasurementMap`, `acAttackVector`,
  `acAttackVector_eq_stealthAttackVector_iff`, `acAttackVector_eq_stealthAttackVector_of_nodalInj`,
  `attackedResidual_acAttackVector`, `passesBDD_acAttackVector_iff`,
  `isBadDataDetected_acAttackVector_iff`.
- Section II Equation (1) vs. Section IV Table I (`\label{Table:arbitrary}`,
  Bus 21) and Table II (`\label{Table:sparse}`, Bus 21):
  `attackVectorNorm_eq_stealthAttackVector_iff`, `attackedResidual_attackVectorNorm_eq_iff`,
  `passesBDD_attacked_attackVectorNorm_of_le`, `attackedResidual_attackVectorNorm_of_ge`,
  `isBadDataDetected_attackVectorNorm_of_lt`, `stealth_vs_attackVectorNorm_of_lt`,
  `erratum1_literal_eq1_acGrid_counterexample`.

## Formalization Notes

- **Section II, Equation (1) (`\label{eq:vector a}`, `main.tex` lines 166–169)**: The prose at
  line 163 derives residual invariance from `a = h(x_attack) - h(x)`, whereas displayed Equation
  (1) writes `a = ‖h(x_attack) - h(x)‖` (wrapping the difference in norm bars), before Equation (4)
  (`\label{eq:attack_vector_final}`, lines 271–278) reverts to signed componentwise differences.
  For vector-valued measurement maps `h : X → Z`, `‖h(x_attack) - h(x)‖` is a real scalar rather
  than an element of `Z`; even on a scalar channel `h : X → ℝ`, `attackVectorNorm h x xAttack`
  preserves the residual iff `h x ≤ h xAttack` (`attackedResidual_attackVectorNorm_eq_iff`), and
  triggers `IsBadDataDetected` whenever `h xAttack < h x` and `0 ≤ τ < 2 * (h x - h xAttack)`
  (`isBadDataDetected_attackVectorNorm_of_lt`, `erratum1_literal_eq1_acGrid_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2409_18331

open Optimization.PolarPowerFlow

/-! ### 1. Nonlinear state estimation, residuals, and Bad Data Detection -/

section SubDefs

variable {X Z : Type*} [Sub Z]

/-- Measurement residual `r = z - h x` comparing the observed measurement `z` against the
state-estimation model prediction `h x` at state `x`. -/
def measurementResidual (z : Z) (h : X → Z) (x : X) : Z := z - h x
lemma measurementResidual_def :
    measurementResidual (X := X) (Z := Z) = fun z h x ↦ z - h x := rfl
@[simp, grind =] lemma measurementResidual_apply (z : Z) (h : X → Z) (x : X) :
    measurementResidual z h x = z - h x := rfl

/-- Canonical stealthy False Data Injection attack vector `a = h xAttack - h x` shifting the
noiseless model output from pre-attack state `x` to target state `xAttack`. -/
def stealthAttackVector (h : X → Z) (x xAttack : X) : Z := h xAttack - h x
lemma stealthAttackVector_def :
    stealthAttackVector (X := X) (Z := Z) = fun h x xAttack ↦ h xAttack - h x := rfl
@[simp, grind =] lemma stealthAttackVector_apply (h : X → Z) (x xAttack : X) :
    stealthAttackVector h x xAttack = h xAttack - h x := rfl

end SubDefs

section AddDefs

/-- Observed measurement `z_attack = z + a` obtained by injecting additive attack vector `a` into
the baseline measurement `z`. -/
def attackedMeasurement {Z : Type*} [Add Z] (z a : Z) : Z := z + a
lemma attackedMeasurement_def {Z : Type*} [Add Z] :
    attackedMeasurement (Z := Z) = fun z a ↦ z + a := rfl
@[simp, grind =] lemma attackedMeasurement_apply {Z : Type*} [Add Z] (z a : Z) :
    attackedMeasurement z a = z + a := rfl

/-- Injecting the zero attack vector leaves the observed measurement unchanged. -/
theorem attackedMeasurement_zero {Z : Type*} [AddZeroClass Z] (z : Z) :
    attackedMeasurement z 0 = z := add_zero z

end AddDefs

section AddGroupResiduals

variable {X Z : Type*} [AddGroup Z]

/-- Post-attack measurement residual `r_attack = (z + a) - h xAttack` evaluated at the injected
target state `xAttack`. -/
def attackedResidual (z a : Z) (h : X → Z) (xAttack : X) : Z :=
  measurementResidual (attackedMeasurement z a) h xAttack
lemma attackedResidual_def :
    attackedResidual (X := X) (Z := Z) =
      fun z a h xAttack ↦ measurementResidual (attackedMeasurement z a) h xAttack := rfl
@[simp, grind =] lemma attackedResidual_apply (z a : Z) (h : X → Z) (xAttack : X) :
    attackedResidual z a h xAttack = measurementResidual (attackedMeasurement z a) h xAttack := rfl

/-- At a noiseless measurement `z = h x`, the measurement residual at `x` vanishes. -/
theorem measurementResidual_self (h : X → Z) (x : X) : measurementResidual (h x) h x = 0 :=
  sub_self (h x)

/-- Under zero injection `a = 0` at the pre-attack state `x`, the post-attack residual agrees with
the baseline residual. -/
theorem attackedResidual_zero (z : Z) (h : X → Z) (x : X) :
    attackedResidual z 0 h x = measurementResidual z h x := by simp

/-- When the target state equals the pre-attack state `x`, `stealthAttackVector h x x` vanishes. -/
theorem stealthAttackVector_self (h : X → Z) (x : X) : stealthAttackVector h x x = 0 :=
  sub_self (h x)

/-- Reversing the pre-attack and post-attack states negates `stealthAttackVector`. -/
theorem stealthAttackVector_neg_swap (h : X → Z) (x xAttack : X) :
    stealthAttackVector h xAttack x = -stealthAttackVector h x xAttack :=
  (neg_sub (h xAttack) (h x)).symm

end AddGroupResiduals

section AddCommGroupResiduals

variable {X Z : Type*} [AddCommGroup Z]

/-- **Residual decomposition identity**: for any baseline state `x` and post-attack state
`xAttack`, the post-attack residual decomposes as
`attackedResidual z a h xAttack = measurementResidual z h x + a - (h xAttack - h x)`. -/
theorem attackedResidual_eq_residual_add_sub (z a : Z) (h : X → Z) (x xAttack : X) :
    attackedResidual z a h xAttack = measurementResidual z h x + a - (h xAttack - h x) := by
  simp only [attackedResidual_apply, attackedMeasurement_apply, measurementResidual_apply]; abel

/-- Transitivity (cocycle additivity) of `stealthAttackVector` across intermediate states:
`(h x₂ - h x₁) + (h x₃ - h x₂) = h x₃ - h x₁`. -/
theorem stealthAttackVector_add_trans (h : X → Z) (x₁ x₂ x₃ : X) :
    stealthAttackVector h x₁ x₂ + stealthAttackVector h x₂ x₃ = stealthAttackVector h x₁ x₃ := by
  simp only [stealthAttackVector_apply]; abel

/-- **Exact residual invariance**: injecting `stealthAttackVector h x xAttack` and evaluating at
`xAttack` leaves the measurement residual identically equal to `measurementResidual z h x`. -/
@[grind =] lemma attackedResidual_stealthAttackVector (z : Z) (h : X → Z) (x xAttack : X) :
    attackedResidual z (stealthAttackVector h x xAttack) h xAttack = measurementResidual z h x := by
  rw [attackedResidual_eq_residual_add_sub, stealthAttackVector_apply, add_sub_cancel_right]

/-- **Uniqueness of exact residual-preserving attack vectors**: the post-attack residual at
`xAttack` equals the pre-attack residual at `x` iff `a = stealthAttackVector h x xAttack`. -/
theorem attackedResidual_eq_measurementResidual_iff (z a : Z) (h : X → Z) (x xAttack : X) :
    attackedResidual z a h xAttack = measurementResidual z h x ↔
      a = stealthAttackVector h x xAttack := by
  constructor
  · intro hEq
    have hDiff : a - stealthAttackVector h x xAttack = 0 := by
      have hDecomp := attackedResidual_eq_residual_add_sub z a h x xAttack
      rw [hEq, ← stealthAttackVector_apply] at hDecomp
      have hAdd : measurementResidual z h x + (a - stealthAttackVector h x xAttack) =
          measurementResidual z h x + 0 := by
        calc
          measurementResidual z h x + (a - stealthAttackVector h x xAttack) =
              measurementResidual z h x + a - stealthAttackVector h x xAttack :=
            (add_sub_assoc (measurementResidual z h x) a (stealthAttackVector h x xAttack)).symm
          _ = measurementResidual z h x := hDecomp.symm
          _ = measurementResidual z h x + 0 := (add_zero _).symm
      exact add_left_cancel hAdd
    exact sub_eq_zero.mp hDiff
  · rintro rfl
    exact attackedResidual_stealthAttackVector z h x xAttack

end AddCommGroupResiduals

section BadDataDetection

variable {X Z : Type*} [SeminormedAddCommGroup Z]

/-- Residue-based Bad Data Detection (BDD) alarm predicate `τ < ‖z - h x‖`: the residual norm
strictly exceeds detection threshold `τ`. -/
def IsBadDataDetected (τ : ℝ) (z : Z) (h : X → Z) (x : X) : Prop :=
  τ < ‖measurementResidual z h x‖
lemma isBadDataDetected_def (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    IsBadDataDetected τ z h x = (τ < ‖measurementResidual z h x‖) := rfl
@[simp, grind =] lemma isBadDataDetected_iff (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    IsBadDataDetected τ z h x ↔ τ < ‖z - h x‖ := Iff.rfl

/-- Residue-based Bad Data Detection (BDD) pass predicate `‖z - h x‖ ≤ τ`: the residual norm lies
within detection threshold `τ`. -/
def PassesBDD (τ : ℝ) (z : Z) (h : X → Z) (x : X) : Prop :=
  ‖measurementResidual z h x‖ ≤ τ
lemma passesBDD_def (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    PassesBDD τ z h x = (‖measurementResidual z h x‖ ≤ τ) := rfl
@[simp, grind =] lemma passesBDD_iff (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    PassesBDD τ z h x ↔ ‖z - h x‖ ≤ τ := Iff.rfl

/-- Absence of a BDD alarm is equivalent to `PassesBDD`. -/
theorem not_isBadDataDetected_iff_passesBDD (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    ¬ IsBadDataDetected τ z h x ↔ PassesBDD τ z h x := not_lt

/-- Failure of `PassesBDD` is equivalent to `IsBadDataDetected`. -/
theorem not_passesBDD_iff_isBadDataDetected (τ : ℝ) (z : Z) (h : X → Z) (x : X) :
    ¬ PassesBDD τ z h x ↔ IsBadDataDetected τ z h x := not_le

/-- Monotonicity of `PassesBDD` with respect to relaxing (increasing) the threshold `τ`. -/
theorem PassesBDD.mono {τ₁ τ₂ : ℝ} {z : Z} {h : X → Z} {x : X}
    (hBDD : PassesBDD τ₁ z h x) (hτ : τ₁ ≤ τ₂) : PassesBDD τ₂ z h x := le_trans hBDD hτ

/-- At a noiseless measurement `z = h x`, `PassesBDD τ (h x) h x` holds if and only if `0 ≤ τ`. -/
theorem passesBDD_self_iff (τ : ℝ) (h : X → Z) (x : X) :
    PassesBDD τ (h x) h x ↔ 0 ≤ τ := by simp

/-- At a noiseless measurement `z = h x`, `PassesBDD τ (h x) h x` holds for every `0 ≤ τ`. -/
theorem passesBDD_self {τ : ℝ} (hτ : 0 ≤ τ) (h : X → Z) (x : X) : PassesBDD τ (h x) h x :=
  (passesBDD_self_iff τ h x).mpr hτ

/-- Scalar residual-difference norm `‖h xAttack - h x‖` representing the literal norm expression
on the right-hand side of the paper's displayed attack equation. -/
def attackVectorNorm (h : X → Z) (x xAttack : X) : ℝ := ‖stealthAttackVector h x xAttack‖
lemma attackVectorNorm_def :
    attackVectorNorm (X := X) (Z := Z) = fun h x xAttack ↦ ‖stealthAttackVector h x xAttack‖ := rfl
@[simp, grind =] lemma attackVectorNorm_apply (h : X → Z) (x xAttack : X) :
    attackVectorNorm h x xAttack = ‖h xAttack - h x‖ := rfl

/-- Nonnegativity of `attackVectorNorm`. -/
theorem attackVectorNorm_nonneg (h : X → Z) (x xAttack : X) :
    0 ≤ attackVectorNorm h x xAttack := norm_nonneg _

/-- On identical pre-attack and post-attack states, `attackVectorNorm h x x` vanishes. -/
theorem attackVectorNorm_self (h : X → Z) (x : X) : attackVectorNorm h x x = 0 := by simp

/-- Symmetry of `attackVectorNorm` under swapping `x` and `xAttack`. -/
theorem attackVectorNorm_symm (h : X → Z) (x xAttack : X) :
    attackVectorNorm h x xAttack = attackVectorNorm h xAttack x := by
  simp only [attackVectorNorm_apply, norm_sub_rev]

/-- Triangle inequality for `attackVectorNorm` across three states `x₁, x₂, x₃`. -/
theorem attackVectorNorm_triangle (h : X → Z) (x₁ x₂ x₃ : X) :
    attackVectorNorm h x₁ x₃ ≤ attackVectorNorm h x₁ x₂ + attackVectorNorm h x₂ x₃ := by
  calc
    attackVectorNorm h x₁ x₃ = ‖(h x₃ - h x₂) + (h x₂ - h x₁)‖ := by
      rw [attackVectorNorm_apply, sub_add_sub_cancel]
    _ ≤ ‖h x₃ - h x₂‖ + ‖h x₂ - h x₁‖ := norm_add_le _ _
    _ = attackVectorNorm h x₁ x₂ + attackVectorNorm h x₂ x₃ := by
      rw [attackVectorNorm_apply, attackVectorNorm_apply, add_comm]

/-- **Norm invariance of the post-attack residual** under `stealthAttackVector`. -/
@[grind =] lemma norm_attackedResidual_stealthAttackVector (z : Z) (h : X → Z) (x xAttack : X) :
    ‖attackedResidual z (stealthAttackVector h x xAttack) h xAttack‖ =
      ‖measurementResidual z h x‖ := by
  rw [attackedResidual_stealthAttackVector]

/-- Exact residual-perturbation norm identity for an arbitrary injection vector `a`:
`‖r_attack - r‖ = ‖a - stealthAttackVector h x xAttack‖`. -/
theorem norm_attackedResidual_sub_measurementResidual (z a : Z) (h : X → Z) (x xAttack : X) :
    ‖attackedResidual z a h xAttack - measurementResidual z h x‖ =
      ‖a - stealthAttackVector h x xAttack‖ := by
  have hSub : attackedResidual z a h xAttack - measurementResidual z h x =
      a - stealthAttackVector h x xAttack := by
    rw [attackedResidual_eq_residual_add_sub z a h x xAttack, stealthAttackVector_apply]; abel
  rw [hSub]

/-- Triangle-inequality upper bound on the post-attack residual norm for an imperfect attack `a`. -/
theorem norm_attackedResidual_le (z a : Z) (h : X → Z) (x xAttack : X) :
    ‖attackedResidual z a h xAttack‖ ≤
      ‖measurementResidual z h x‖ + ‖a - stealthAttackVector h x xAttack‖ := by
  have hSplit : attackedResidual z a h xAttack =
      measurementResidual z h x + (a - stealthAttackVector h x xAttack) := by
    rw [attackedResidual_eq_residual_add_sub z a h x xAttack, stealthAttackVector_apply]; abel
  rw [hSplit]
  exact norm_add_le _ _

/-- Sufficient condition for an imperfect attack vector `a` to pass BDD at threshold `τ`. -/
theorem passesBDD_attacked_of_norm_sub_le {τ : ℝ} {z a : Z} {h : X → Z} {x xAttack : X}
    (hBound : ‖measurementResidual z h x‖ + ‖a - stealthAttackVector h x xAttack‖ ≤ τ) :
    PassesBDD τ (attackedMeasurement z a) h xAttack := by
  rw [passesBDD_def, ← attackedResidual_apply]
  exact le_trans (norm_attackedResidual_le z a h x xAttack) hBound

/-- **BDD stealthiness equivalence (`PassesBDD`)**: injecting `stealthAttackVector h x xAttack`
passes BDD at `xAttack` if and only if the baseline measurement `z` passes BDD at `x`. -/
theorem passesBDD_attacked_stealthAttackVector_iff
    (τ : ℝ) (z : Z) (h : X → Z) (x xAttack : X) :
    PassesBDD τ (attackedMeasurement z (stealthAttackVector h x xAttack)) h xAttack ↔
      PassesBDD τ z h x := by
  rw [passesBDD_def, passesBDD_def, ← attackedResidual_apply,
    norm_attackedResidual_stealthAttackVector]

/-- **BDD alarm invariance (`IsBadDataDetected`)**: injecting `stealthAttackVector h x xAttack`
triggers BDD at `xAttack` if and only if the baseline measurement `z` triggers BDD at `x`. -/
theorem isBadDataDetected_attacked_stealthAttackVector_iff
    (τ : ℝ) (z : Z) (h : X → Z) (x xAttack : X) :
    IsBadDataDetected τ (attackedMeasurement z (stealthAttackVector h x xAttack)) h xAttack ↔
      IsBadDataDetected τ z h x := by
  rw [isBadDataDetected_def, isBadDataDetected_def, ← attackedResidual_apply,
    norm_attackedResidual_stealthAttackVector]

end BadDataDetection

section NormedSeparation

/-- Over a separated normed group, `attackVectorNorm h x xAttack = 0` iff `h xAttack = h x`. -/
theorem attackVectorNorm_eq_zero_iff {X Z : Type*} [NormedAddCommGroup Z]
    (h : X → Z) (x xAttack : X) :
    attackVectorNorm h x xAttack = 0 ↔ h xAttack = h x := by
  rw [attackVectorNorm_apply, norm_eq_zero, sub_eq_zero]

end NormedSeparation

section DCLinearSpecialCase

variable {R X Z : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Z] [Module R X] [Module R Z]

/-- **Linear (DC) FDI attack formula**: for any linear measurement operator `H : X →ₗ[R] Z`, the
canonical stealthy attack vector equals `H (xAttack - x)`. -/
theorem stealthAttackVector_linear (H : X →ₗ[R] Z) (x xAttack : X) :
    stealthAttackVector H x xAttack = H (xAttack - x) := by
  rw [stealthAttackVector_apply, map_sub]

/-- Every canonical stealthy attack vector for a linear measurement model `H` lies in the column
space (range) `LinearMap.range H`. -/
theorem stealthAttackVector_linear_mem_range (H : X →ₗ[R] Z) (x xAttack : X) :
    stealthAttackVector H x xAttack ∈ LinearMap.range H :=
  ⟨xAttack - x, (stealthAttackVector_linear H x xAttack).symm⟩

/-- **Range characterization of linear (DC) stealthy FDI attacks**: at any baseline state `x`, an
attack vector `a : Z` arises as `stealthAttackVector H x xAttack` for some target state `xAttack`
if and only if `a ∈ LinearMap.range H`. -/
theorem exists_stealthAttackVector_linear_iff_mem_range (H : X →ₗ[R] Z) (x : X) (a : Z) :
    (∃ xAttack : X, stealthAttackVector H x xAttack = a) ↔ a ∈ LinearMap.range H := by
  constructor
  · rintro ⟨xAttack, rfl⟩; exact stealthAttackVector_linear_mem_range H x xAttack
  · rintro ⟨c, rfl⟩; refine ⟨x + c, ?_⟩; rw [stealthAttackVector_linear, add_sub_cancel_left]

end DCLinearSpecialCase

/-! ### 2. Polar AC power-system measurement space and structured attack vector -/

/-- Structured AC power-system measurement space over vertex type `Bus` and directed branch type
`Branch`, bundling directed branch active/reactive power flows `(P_from, Q_from, P_to, Q_to)`,
nodal active/reactive power injections `(P_inj, Q_inj)`, and complex bus voltage phasors `V ∠ θ`. -/
abbrev ACMeasurementSpace (Bus Branch : Type*) : Type _ :=
  ((Branch → ℝ) × (Branch → ℝ) × (Branch → ℝ) × (Branch → ℝ)) ×
    ((Bus → ℝ) × (Bus → ℝ)) × (Bus → ℂ)

section ACMeasurementAPI

variable {Bus Branch : Type*}

/-- Constructor assembling an element of `ACMeasurementSpace Bus Branch` from its four branch-flow
profiles, two nodal-injection profiles, and complex bus voltage phasor profile. -/
def mkACMeasurement (pFrom qFrom pTo qTo : Branch → ℝ) (pInj qInj : Bus → ℝ) (phasor : Bus → ℂ) :
    ACMeasurementSpace Bus Branch :=
  ((pFrom, qFrom, pTo, qTo), (pInj, qInj), phasor)
lemma mkACMeasurement_def (pFrom qFrom pTo qTo : Branch → ℝ) (pInj qInj : Bus → ℝ)
    (phasor : Bus → ℂ) :
    mkACMeasurement pFrom qFrom pTo qTo pInj qInj phasor =
      ((pFrom, qFrom, pTo, qTo), (pInj, qInj), phasor) := rfl

/-- Sending-end branch active power flow component `P_from : Branch → ℝ` of an AC measurement. -/
def measPFrom (w : ACMeasurementSpace Bus Branch) : Branch → ℝ := w.1.1
/-- Sending-end branch reactive power flow component `Q_from : Branch → ℝ` of an AC measurement. -/
def measQFrom (w : ACMeasurementSpace Bus Branch) : Branch → ℝ := w.1.2.1
/-- Receiving-end branch active power flow component `P_to : Branch → ℝ` of an AC measurement. -/
def measPTo (w : ACMeasurementSpace Bus Branch) : Branch → ℝ := w.1.2.2.1
/-- Receiving-end branch reactive power flow component `Q_to : Branch → ℝ` of an AC measurement. -/
def measQTo (w : ACMeasurementSpace Bus Branch) : Branch → ℝ := w.1.2.2.2
/-- Nodal active power injection component `P_inj : Bus → ℝ` of an AC measurement. -/
def measPInj (w : ACMeasurementSpace Bus Branch) : Bus → ℝ := w.2.1.1
/-- Nodal reactive power injection component `Q_inj : Bus → ℝ` of an AC measurement. -/
def measQInj (w : ACMeasurementSpace Bus Branch) : Bus → ℝ := w.2.1.2
/-- Complex bus voltage phasor component `V ∠ θ : Bus → ℂ` of an AC measurement. -/
def measPhasor (w : ACMeasurementSpace Bus Branch) : Bus → ℂ := w.2.2

lemma measPFrom_def (w : ACMeasurementSpace Bus Branch) : measPFrom w = w.1.1 := rfl
lemma measQFrom_def (w : ACMeasurementSpace Bus Branch) : measQFrom w = w.1.2.1 := rfl
lemma measPTo_def (w : ACMeasurementSpace Bus Branch) : measPTo w = w.1.2.2.1 := rfl
lemma measQTo_def (w : ACMeasurementSpace Bus Branch) : measQTo w = w.1.2.2.2 := rfl
lemma measPInj_def (w : ACMeasurementSpace Bus Branch) : measPInj w = w.2.1.1 := rfl
lemma measQInj_def (w : ACMeasurementSpace Bus Branch) : measQInj w = w.2.1.2 := rfl
lemma measPhasor_def (w : ACMeasurementSpace Bus Branch) : measPhasor w = w.2.2 := rfl

@[simp, grind =] lemma measPFrom_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measPFrom (mkACMeasurement pF qF pT qT pI qI ph) = pF := rfl
@[simp, grind =] lemma measQFrom_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measQFrom (mkACMeasurement pF qF pT qT pI qI ph) = qF := rfl
@[simp, grind =] lemma measPTo_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measPTo (mkACMeasurement pF qF pT qT pI qI ph) = pT := rfl
@[simp, grind =] lemma measQTo_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measQTo (mkACMeasurement pF qF pT qT pI qI ph) = qT := rfl
@[simp, grind =] lemma measPInj_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measPInj (mkACMeasurement pF qF pT qT pI qI ph) = pI := rfl
@[simp, grind =] lemma measQInj_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measQInj (mkACMeasurement pF qF pT qT pI qI ph) = qI := rfl
@[simp, grind =] lemma measPhasor_mkACMeasurement (pF qF pT qT : Branch → ℝ) (pI qI : Bus → ℝ)
    (ph : Bus → ℂ) : measPhasor (mkACMeasurement pF qF pT qT pI qI ph) = ph := rfl
@[simp, grind =] lemma mkACMeasurement_eta (w : ACMeasurementSpace Bus Branch) :
    mkACMeasurement (measPFrom w) (measQFrom w) (measPTo w) (measQTo w)
      (measPInj w) (measQInj w) (measPhasor w) = w := rfl

@[simp, grind =] lemma measPFrom_zero : measPFrom (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measQFrom_zero : measQFrom (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measPTo_zero : measPTo (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measQTo_zero : measQTo (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measPInj_zero : measPInj (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measQInj_zero : measQInj (0 : ACMeasurementSpace Bus Branch) = 0 := rfl
@[simp, grind =] lemma measPhasor_zero : measPhasor (0 : ACMeasurementSpace Bus Branch) = 0 := rfl

@[simp, grind =] lemma measPFrom_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPFrom (w₁ + w₂) = measPFrom w₁ + measPFrom w₂ := rfl
@[simp, grind =] lemma measQFrom_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQFrom (w₁ + w₂) = measQFrom w₁ + measQFrom w₂ := rfl
@[simp, grind =] lemma measPTo_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPTo (w₁ + w₂) = measPTo w₁ + measPTo w₂ := rfl
@[simp, grind =] lemma measQTo_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQTo (w₁ + w₂) = measQTo w₁ + measQTo w₂ := rfl
@[simp, grind =] lemma measPInj_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPInj (w₁ + w₂) = measPInj w₁ + measPInj w₂ := rfl
@[simp, grind =] lemma measQInj_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQInj (w₁ + w₂) = measQInj w₁ + measQInj w₂ := rfl
@[simp, grind =] lemma measPhasor_add (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPhasor (w₁ + w₂) = measPhasor w₁ + measPhasor w₂ := rfl

@[simp, grind =] lemma measPFrom_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPFrom (w₁ - w₂) = measPFrom w₁ - measPFrom w₂ := rfl
@[simp, grind =] lemma measQFrom_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQFrom (w₁ - w₂) = measQFrom w₁ - measQFrom w₂ := rfl
@[simp, grind =] lemma measPTo_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPTo (w₁ - w₂) = measPTo w₁ - measPTo w₂ := rfl
@[simp, grind =] lemma measQTo_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQTo (w₁ - w₂) = measQTo w₁ - measQTo w₂ := rfl
@[simp, grind =] lemma measPInj_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPInj (w₁ - w₂) = measPInj w₁ - measPInj w₂ := rfl
@[simp, grind =] lemma measQInj_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measQInj (w₁ - w₂) = measQInj w₁ - measQInj w₂ := rfl
@[simp, grind =] lemma measPhasor_sub (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    measPhasor (w₁ - w₂) = measPhasor w₁ - measPhasor w₂ := rfl

/-- **Componentwise extensionality on `ACMeasurementSpace`**: two AC measurement vectors are equal
when all four branch-flow profiles, both nodal-injection profiles, and the voltage-phasor profile
agree. -/
theorem acMeasurementSpace_ext {w₁ w₂ : ACMeasurementSpace Bus Branch}
    (hpFrom : measPFrom w₁ = measPFrom w₂) (hqFrom : measQFrom w₁ = measQFrom w₂)
    (hpTo : measPTo w₁ = measPTo w₂) (hqTo : measQTo w₁ = measQTo w₂)
    (hpInj : measPInj w₁ = measPInj w₂) (hqInj : measQInj w₁ = measQInj w₂)
    (hPhasor : measPhasor w₁ = measPhasor w₂) : w₁ = w₂ := by
  rcases w₁ with ⟨⟨pf₁, qf₁, pt₁, qt₁⟩, ⟨pi₁, qi₁⟩, ph₁⟩
  rcases w₂ with ⟨⟨pf₂, qf₂, pt₂, qt₂⟩, ⟨pi₂, qi₂⟩, ph₂⟩
  cases hpFrom; cases hqFrom; cases hpTo; cases hqTo; cases hpInj; cases hqInj; cases hPhasor; rfl

/-- Equivalence form of `acMeasurementSpace_ext`. -/
theorem acMeasurementSpace_ext_iff (w₁ w₂ : ACMeasurementSpace Bus Branch) :
    w₁ = w₂ ↔
      measPFrom w₁ = measPFrom w₂ ∧ measQFrom w₁ = measQFrom w₂ ∧
        measPTo w₁ = measPTo w₂ ∧ measQTo w₁ = measQTo w₂ ∧
        measPInj w₁ = measPInj w₂ ∧ measQInj w₁ = measQInj w₂ ∧
        measPhasor w₁ = measPhasor w₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩; exact acMeasurementSpace_ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- Structured AC False Data Injection attack vector assembling post-minus-pre branch active and
reactive power flow increments across all directed branches, post-minus-pre nodal active and
reactive power injection increments, and post-minus-pre complex polar voltage phasor increments. -/
noncomputable def acAttackVector (grid : PiCircuitGrid Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ) :
    ACMeasurementSpace Bus Branch :=
  mkACMeasurement
    (fun e ↦ grid.branchActiveFrom vTilde θTilde e - grid.branchActiveFrom v θ e)
    (fun e ↦ grid.branchReactiveFrom vTilde θTilde e - grid.branchReactiveFrom v θ e)
    (fun e ↦ grid.branchActiveTo vTilde θTilde e - grid.branchActiveTo v θ e)
    (fun e ↦ grid.branchReactiveTo vTilde θTilde e - grid.branchReactiveTo v θ e)
    (fun m ↦ pInjPost m - pInjPre m)
    (fun m ↦ qInjPost m - qInjPre m)
    (fun m ↦ polarPhasor (vTilde m) (θTilde m) - polarPhasor (v m) (θ m))

lemma acAttackVector_def (grid : PiCircuitGrid Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ) :
    acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost =
      mkACMeasurement
        (fun e ↦ grid.branchActiveFrom vTilde θTilde e - grid.branchActiveFrom v θ e)
        (fun e ↦ grid.branchReactiveFrom vTilde θTilde e - grid.branchReactiveFrom v θ e)
        (fun e ↦ grid.branchActiveTo vTilde θTilde e - grid.branchActiveTo v θ e)
        (fun e ↦ grid.branchReactiveTo vTilde θTilde e - grid.branchReactiveTo v θ e)
        (fun m ↦ pInjPost m - pInjPre m)
        (fun m ↦ qInjPost m - qInjPre m)
        (fun m ↦ polarPhasor (vTilde m) (θTilde m) - polarPhasor (v m) (θ m)) := rfl

@[simp, grind =] lemma measPFrom_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) : measPFrom (acAttackVector g v θ vT θT p0 q0 p1 q1) =
      fun e ↦ g.branchActiveFrom vT θT e - g.branchActiveFrom v θ e := rfl
@[simp, grind =] lemma measQFrom_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) : measQFrom (acAttackVector g v θ vT θT p0 q0 p1 q1) =
      fun e ↦ g.branchReactiveFrom vT θT e - g.branchReactiveFrom v θ e := rfl
@[simp, grind =] lemma measPTo_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) : measPTo (acAttackVector g v θ vT θT p0 q0 p1 q1) =
      fun e ↦ g.branchActiveTo vT θT e - g.branchActiveTo v θ e := rfl
@[simp, grind =] lemma measQTo_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) : measQTo (acAttackVector g v θ vT θT p0 q0 p1 q1) =
      fun e ↦ g.branchReactiveTo vT θT e - g.branchReactiveTo v θ e := rfl
@[simp, grind =] lemma measPInj_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) :
    measPInj (acAttackVector g v θ vT θT p0 q0 p1 q1) = fun m ↦ p1 m - p0 m := rfl
@[simp, grind =] lemma measQInj_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) :
    measQInj (acAttackVector g v θ vT θT p0 q0 p1 q1) = fun m ↦ q1 m - q0 m := rfl
@[simp, grind =] lemma measPhasor_acAttackVector (g : PiCircuitGrid Bus Branch)
    (v θ vT θT p0 q0 p1 q1 : Bus → ℝ) : measPhasor (acAttackVector g v θ vT θT p0 q0 p1 q1) =
      fun m ↦ polarPhasor (vT m) (θT m) - polarPhasor (v m) (θ m) := rfl

/-- When pre-attack and post-attack states and nodal injections coincide, `acAttackVector` vanishes
identically across all measurement channels. -/
theorem acAttackVector_self (grid : PiCircuitGrid Bus Branch) (v θ pInj qInj : Bus → ℝ) :
    acAttackVector grid v θ v θ pInj qInj pInj qInj = 0 := by
  apply acMeasurementSpace_ext <;> ext <;> simp

end ACMeasurementAPI

section ACMeasurementMap

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- Nonlinear polar AC power-system measurement operator mapping a polar bus state
`x = (v, θ) : (Bus → ℝ) × (Bus → ℝ)` on `grid` to its branch active/reactive power flows, nodal
active/reactive power injections, and complex bus voltage phasors. -/
noncomputable def acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) : ACMeasurementSpace Bus Branch :=
  mkACMeasurement (grid.branchActiveFrom x.1 x.2) (grid.branchReactiveFrom x.1 x.2)
    (grid.branchActiveTo x.1 x.2) (grid.branchReactiveTo x.1 x.2)
    (grid.nodalActiveInj x.1 x.2) (grid.nodalReactiveInj x.1 x.2)
    (fun m ↦ polarPhasor (x.1 m) (x.2 m))
lemma acMeasurementMap_def (grid : PiCircuitGrid Bus Branch) (x : (Bus → ℝ) × (Bus → ℝ)) :
    acMeasurementMap grid x =
      mkACMeasurement (grid.branchActiveFrom x.1 x.2) (grid.branchReactiveFrom x.1 x.2)
        (grid.branchActiveTo x.1 x.2) (grid.branchReactiveTo x.1 x.2)
        (grid.nodalActiveInj x.1 x.2) (grid.nodalReactiveInj x.1 x.2)
        (fun m ↦ polarPhasor (x.1 m) (x.2 m)) := rfl

@[simp, grind =] lemma measPFrom_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measPFrom (acMeasurementMap grid x) = grid.branchActiveFrom x.1 x.2 := rfl
@[simp, grind =] lemma measQFrom_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measQFrom (acMeasurementMap grid x) = grid.branchReactiveFrom x.1 x.2 := rfl
@[simp, grind =] lemma measPTo_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measPTo (acMeasurementMap grid x) = grid.branchActiveTo x.1 x.2 := rfl
@[simp, grind =] lemma measQTo_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measQTo (acMeasurementMap grid x) = grid.branchReactiveTo x.1 x.2 := rfl
@[simp, grind =] lemma measPInj_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measPInj (acMeasurementMap grid x) = grid.nodalActiveInj x.1 x.2 := rfl
@[simp, grind =] lemma measQInj_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measQInj (acMeasurementMap grid x) = grid.nodalReactiveInj x.1 x.2 := rfl
@[simp, grind =] lemma measPhasor_acMeasurementMap (grid : PiCircuitGrid Bus Branch)
    (x : (Bus → ℝ) × (Bus → ℝ)) :
    measPhasor (acMeasurementMap grid x) = fun m ↦ polarPhasor (x.1 m) (x.2 m) := rfl

/-- Uniform `2π` phase-angle periodicity of the full AC + PMU measurement operator
`acMeasurementMap`. -/
theorem acMeasurementMap_add_two_pi (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    acMeasurementMap grid (v, fun m ↦ θ m + 2 * Real.pi) = acMeasurementMap grid (v, θ) := by
  apply acMeasurementSpace_ext
  · ext e; simp [polarActiveFlow_shift_angle]
  · ext e; simp [polarReactiveFlow_shift_angle]
  · ext e; simp [polarActiveFlow_shift_angle]
  · ext e; simp [polarReactiveFlow_shift_angle]
  · ext m; exact grid.nodalActiveInj_shift_angle v θ (2 * Real.pi) m
  · ext m; exact grid.nodalReactiveInj_shift_angle v θ (2 * Real.pi) m
  · ext m; exact polarPhasor_add_two_pi (v m) (θ m)

/-- **Necessary and sufficient nodal-injection consistency for AC attack stealthiness**:
`acAttackVector` equals `stealthAttackVector (acMeasurementMap grid) (v, θ) (vTilde, θTilde)` if
and only if the reported active and reactive nodal injection increments agree with the network
nodal injection increments at every bus `m`. -/
theorem acAttackVector_eq_stealthAttackVector_iff (grid : PiCircuitGrid Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ) :
    acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost =
      stealthAttackVector (acMeasurementMap grid) (v, θ) (vTilde, θTilde) ↔
      (∀ m : Bus, pInjPost m - pInjPre m =
        grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m) ∧
      (∀ m : Bus, qInjPost m - qInjPre m =
        grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj v θ m) := by
  rw [acMeasurementSpace_ext_iff]; simp [funext_iff]

/-- **AC attack stealthiness from exact AC power-flow nodal balance**: when the pre-attack and
post-attack nodal power injections equal `grid.nodalActiveInj` and `grid.nodalReactiveInj`,
`acAttackVector` coincides identically with `stealthAttackVector (acMeasurementMap grid)`. -/
theorem acAttackVector_eq_stealthAttackVector_of_nodalInj (grid : PiCircuitGrid Bus Branch)
    (v θ vTilde θTilde : Bus → ℝ) {pInjPre qInjPre pInjPost qInjPost : Bus → ℝ}
    (hpPre : pInjPre = grid.nodalActiveInj v θ) (hqPre : qInjPre = grid.nodalReactiveInj v θ)
    (hpPost : pInjPost = grid.nodalActiveInj vTilde θTilde)
    (hqPost : qInjPost = grid.nodalReactiveInj vTilde θTilde) :
    acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost =
      stealthAttackVector (acMeasurementMap grid) (v, θ) (vTilde, θTilde) := by
  subst hpPre; subst hqPre; subst hpPost; subst hqPost
  exact (acAttackVector_eq_stealthAttackVector_iff grid v θ vTilde θTilde _ _ _ _).mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Direct specialization of `acAttackVector_eq_stealthAttackVector_of_nodalInj` evaluated on
`grid.nodalActiveInj` and `grid.nodalReactiveInj`. -/
theorem acAttackVector_nodalInj_eq_stealthAttackVector (grid : PiCircuitGrid Bus Branch)
    (v θ vTilde θTilde : Bus → ℝ) :
    acAttackVector grid v θ vTilde θTilde
        (grid.nodalActiveInj v θ) (grid.nodalReactiveInj v θ)
        (grid.nodalActiveInj vTilde θTilde) (grid.nodalReactiveInj vTilde θTilde) =
      stealthAttackVector (acMeasurementMap grid) (v, θ) (vTilde, θTilde) :=
  acAttackVector_eq_stealthAttackVector_of_nodalInj grid v θ vTilde θTilde rfl rfl rfl rfl

/-- **Exact AC residual invariance**: whenever the active and reactive nodal injection increments
match those induced by `(v, θ)` and `(vTilde, θTilde)`, injecting `acAttackVector` leaves the
nonlinear AC state-estimation residual identically invariant. -/
theorem attackedResidual_acAttackVector (grid : PiCircuitGrid Bus Branch)
    (z : ACMeasurementSpace Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ)
    (hp : ∀ m : Bus, pInjPost m - pInjPre m =
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m)
    (hq : ∀ m : Bus, qInjPost m - qInjPre m =
      grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj v θ m) :
    attackedResidual z
        (acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost)
        (acMeasurementMap grid) (vTilde, θTilde) =
      measurementResidual z (acMeasurementMap grid) (v, θ) := by
  rw [(acAttackVector_eq_stealthAttackVector_iff grid v θ vTilde θTilde
    pInjPre qInjPre pInjPost qInjPost).mpr ⟨hp, hq⟩, attackedResidual_stealthAttackVector]

/-- Unconditional AC residual invariance when `acAttackVector` is formed directly from
`grid.nodalActiveInj` and `grid.nodalReactiveInj`. -/
theorem attackedResidual_acAttackVector_nodalInj (grid : PiCircuitGrid Bus Branch)
    (z : ACMeasurementSpace Bus Branch) (v θ vTilde θTilde : Bus → ℝ) :
    attackedResidual z
        (acAttackVector grid v θ vTilde θTilde
          (grid.nodalActiveInj v θ) (grid.nodalReactiveInj v θ)
          (grid.nodalActiveInj vTilde θTilde) (grid.nodalReactiveInj vTilde θTilde))
        (acMeasurementMap grid) (vTilde, θTilde) =
      measurementResidual z (acMeasurementMap grid) (v, θ) :=
  attackedResidual_acAttackVector grid z v θ vTilde θTilde _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If the reported active-power injection increment at even a single bus `m` disagrees with the
AC network nodal-injection increment, `acAttackVector` fails to preserve the AC measurement
residual. -/
theorem attackedResidual_acAttackVector_ne_of_nodalActiveInj_mismatch
    (grid : PiCircuitGrid Bus Branch) (z : ACMeasurementSpace Bus Branch)
    {v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ} {m : Bus}
    (hm : pInjPost m - pInjPre m ≠
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m) :
    attackedResidual z
        (acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost)
        (acMeasurementMap grid) (vTilde, θTilde) ≠
      measurementResidual z (acMeasurementMap grid) (v, θ) := by
  intro hEq
  rw [attackedResidual_eq_measurementResidual_iff, acAttackVector_eq_stealthAttackVector_iff]
    at hEq
  exact hm (hEq.1 m)

end ACMeasurementMap

section ACMeasurementBDD

variable {Bus Branch : Type*} [Fintype Bus] [Fintype Branch] [DecidableEq Bus]

/-- Norm invariance of the nonlinear AC post-attack residual under `acAttackVector` when nodal
injection increments satisfy AC power-flow consistency. -/
theorem norm_attackedResidual_acAttackVector (grid : PiCircuitGrid Bus Branch)
    (z : ACMeasurementSpace Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ)
    (hp : ∀ m : Bus, pInjPost m - pInjPre m =
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m)
    (hq : ∀ m : Bus, qInjPost m - qInjPre m =
      grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj v θ m) :
    ‖attackedResidual z
        (acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost)
        (acMeasurementMap grid) (vTilde, θTilde)‖ =
      ‖measurementResidual z (acMeasurementMap grid) (v, θ)‖ := by
  rw [attackedResidual_acAttackVector grid z v θ vTilde θTilde
    pInjPre qInjPre pInjPost qInjPost hp hq]

/-- **AC BDD stealthiness equivalence (`PassesBDD`)**: over any finite $\Pi$-circuit grid,
injecting `acAttackVector` with consistent nodal-injection increments passes residue-based BDD at
`(vTilde, θTilde)` if and only if the pre-attack measurement `z` passes BDD at `(v, θ)`. -/
theorem passesBDD_acAttackVector_iff (grid : PiCircuitGrid Bus Branch) (τ : ℝ)
    (z : ACMeasurementSpace Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ)
    (hp : ∀ m : Bus, pInjPost m - pInjPre m =
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m)
    (hq : ∀ m : Bus, qInjPost m - qInjPre m =
      grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj v θ m) :
    PassesBDD τ
        (attackedMeasurement z
          (acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost))
        (acMeasurementMap grid) (vTilde, θTilde) ↔
      PassesBDD τ z (acMeasurementMap grid) (v, θ) := by
  rw [passesBDD_def, passesBDD_def, ← attackedResidual_apply,
    norm_attackedResidual_acAttackVector grid z v θ vTilde θTilde
      pInjPre qInjPre pInjPost qInjPost hp hq]

/-- **AC BDD alarm equivalence (`IsBadDataDetected`)**: over any finite $\Pi$-circuit grid,
injecting `acAttackVector` with consistent nodal-injection increments triggers BDD at
`(vTilde, θTilde)` if and only if `z` triggers BDD at `(v, θ)`. -/
theorem isBadDataDetected_acAttackVector_iff (grid : PiCircuitGrid Bus Branch) (τ : ℝ)
    (z : ACMeasurementSpace Bus Branch)
    (v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost : Bus → ℝ)
    (hp : ∀ m : Bus, pInjPost m - pInjPre m =
      grid.nodalActiveInj vTilde θTilde m - grid.nodalActiveInj v θ m)
    (hq : ∀ m : Bus, qInjPost m - qInjPre m =
      grid.nodalReactiveInj vTilde θTilde m - grid.nodalReactiveInj v θ m) :
    IsBadDataDetected τ
        (attackedMeasurement z
          (acAttackVector grid v θ vTilde θTilde pInjPre qInjPre pInjPost qInjPost))
        (acMeasurementMap grid) (vTilde, θTilde) ↔
      IsBadDataDetected τ z (acMeasurementMap grid) (v, θ) := by
  rw [isBadDataDetected_def, isBadDataDetected_def, ← attackedResidual_apply,
    norm_attackedResidual_acAttackVector grid z v θ vTilde θTilde
      pInjPre qInjPre pInjPost qInjPost hp hq]

/-- Direct specialization of `passesBDD_acAttackVector_iff` when `acAttackVector` is evaluated on
`grid.nodalActiveInj` and `grid.nodalReactiveInj`. -/
theorem passesBDD_acAttackVector_nodalInj_iff (grid : PiCircuitGrid Bus Branch) (τ : ℝ)
    (z : ACMeasurementSpace Bus Branch) (v θ vTilde θTilde : Bus → ℝ) :
    PassesBDD τ
        (attackedMeasurement z
          (acAttackVector grid v θ vTilde θTilde
            (grid.nodalActiveInj v θ) (grid.nodalReactiveInj v θ)
            (grid.nodalActiveInj vTilde θTilde) (grid.nodalReactiveInj vTilde θTilde)))
        (acMeasurementMap grid) (vTilde, θTilde) ↔
      PassesBDD τ z (acMeasurementMap grid) (v, θ) :=
  passesBDD_acAttackVector_iff grid τ z v θ vTilde θTilde _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

end ACMeasurementBDD

/-! ### 3. Scalar-norm discrepancy characterization and passive AC grid counterexample -/

section ScalarDiscrepancy

variable {X : Type*}

/-- On a real scalar measurement channel `h : X → ℝ`, `attackVectorNorm h x xAttack` reduces to
`|h xAttack - h x|`. -/
theorem attackVectorNorm_real_eq_abs (h : X → ℝ) (x xAttack : X) :
    attackVectorNorm h x xAttack = |h xAttack - h x| :=
  Real.norm_eq_abs (h xAttack - h x)

/-- **Sharp coincidence characterization on `ℝ`**: the nonnegative scalar
`attackVectorNorm h x xAttack = ‖h xAttack - h x‖` equals the signed difference
`stealthAttackVector h x xAttack = h xAttack - h x` if and only if `h x ≤ h xAttack`. -/
theorem attackVectorNorm_eq_stealthAttackVector_iff (h : X → ℝ) (x xAttack : X) :
    attackVectorNorm h x xAttack = stealthAttackVector h x xAttack ↔ h x ≤ h xAttack := by
  rw [attackVectorNorm_real_eq_abs, stealthAttackVector_apply, abs_eq_self, sub_nonneg]

/-- **Sharp residual-invariance characterization for `attackVectorNorm` on `ℝ`**: injecting
`attackVectorNorm h x xAttack` preserves the scalar measurement residual if and only if
`h x ≤ h xAttack`. -/
theorem attackedResidual_attackVectorNorm_eq_iff (z : ℝ) (h : X → ℝ) (x xAttack : X) :
    attackedResidual z (attackVectorNorm h x xAttack) h xAttack = measurementResidual z h x ↔
      h x ≤ h xAttack := by
  rw [attackedResidual_eq_measurementResidual_iff, attackVectorNorm_eq_stealthAttackVector_iff]

/-- Under the monotonicity condition `h x ≤ h xAttack`, injecting `attackVectorNorm h x xAttack`
preserves `PassesBDD` on a real scalar measurement channel. -/
theorem passesBDD_attacked_attackVectorNorm_of_le {τ z : ℝ} {h : X → ℝ} {x xAttack : X}
    (hle : h x ≤ h xAttack) :
    PassesBDD τ (attackedMeasurement z (attackVectorNorm h x xAttack)) h xAttack ↔
      PassesBDD τ z h x := by
  rw [(attackVectorNorm_eq_stealthAttackVector_iff h x xAttack).mpr hle]
  exact passesBDD_attacked_stealthAttackVector_iff τ z h x xAttack

/-- When `h xAttack ≤ h x`, injecting `attackVectorNorm h x xAttack` shifts the post-attack scalar
residual upward by `2 * (h x - h xAttack)`. -/
theorem attackedResidual_attackVectorNorm_of_ge (z : ℝ) (h : X → ℝ) {x xAttack : X}
    (hge : h xAttack ≤ h x) :
    attackedResidual z (attackVectorNorm h x xAttack) h xAttack =
      measurementResidual z h x + 2 * (h x - h xAttack) := by
  have hAbs : |h xAttack - h x| = h x - h xAttack := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  rw [attackedResidual_apply, attackedMeasurement_apply, measurementResidual_apply,
    measurementResidual_apply, attackVectorNorm_real_eq_abs, hAbs]
  ring

/-- **Strict BDD detection of `attackVectorNorm` under decreasing measurements**: whenever
`h xAttack < h x`, `z = h x` is noiseless, and `0 ≤ τ < 2 * (h x - h xAttack)`, the baseline
measurement passes BDD whereas injecting `attackVectorNorm h x xAttack` strictly triggers
`IsBadDataDetected`. -/
theorem isBadDataDetected_attackVectorNorm_of_lt (h : X → ℝ) {x xAttack : X} {z τ : ℝ}
    (hlt : h xAttack < h x) (hz : z = h x) (hτ0 : 0 ≤ τ)
    (hτ : τ < 2 * (h x - h xAttack)) :
    PassesBDD τ z h x ∧
      IsBadDataDetected τ (attackedMeasurement z (attackVectorNorm h x xAttack)) h xAttack := by
  subst hz
  refine ⟨passesBDD_self hτ0 h x, ?_⟩
  rw [isBadDataDetected_def, ← attackedResidual_apply,
    attackedResidual_attackVectorNorm_of_ge (h x) h (le_of_lt hlt),
    measurementResidual_self, zero_add, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact hτ

/-- Bundled stealth-versus-detection contrast on a noiseless scalar measurement `z = h x` whenever
`h xAttack < h x` and `0 ≤ τ < 2 * (h x - h xAttack)`: the baseline measurement passes BDD,
`stealthAttackVector` preserves `PassesBDD`, and `attackVectorNorm` triggers `IsBadDataDetected`
(`¬ PassesBDD`). -/
theorem stealth_vs_attackVectorNorm_of_lt (h : X → ℝ) (x xAttack : X) (τ : ℝ)
    (hlt : h xAttack < h x) (hτ0 : 0 ≤ τ) (hτ : τ < 2 * (h x - h xAttack)) :
    PassesBDD τ (h x) h x ∧
      PassesBDD τ (attackedMeasurement (h x) (stealthAttackVector h x xAttack)) h xAttack ∧
      IsBadDataDetected τ
        (attackedMeasurement (h x) (attackVectorNorm h x xAttack)) h xAttack ∧
      ¬ PassesBDD τ
        (attackedMeasurement (h x) (attackVectorNorm h x xAttack)) h xAttack := by
  obtain ⟨hPassPre, hDetNorm⟩ := isBadDataDetected_attackVectorNorm_of_lt h hlt rfl hτ0 hτ
  exact ⟨hPassPre,
    (passesBDD_attacked_stealthAttackVector_iff τ (h x) h x xAttack).mpr hPassPre,
    hDetNorm, (not_passesBDD_iff_isBadDataDetected τ _ h xAttack).mpr hDetNorm⟩

end ScalarDiscrepancy

section ACGridCounterexample

/-- **Standing-assumption-compliant passive AC $\Pi$-circuit counterexample**: on
`twoBusPassiveGrid : PiCircuitGrid (Fin 2) (Fin 1)`, there exist concrete pre-attack and
post-attack states `(v, θ)` and `(vTilde, θTilde)` and a positive threshold `τ > 0` satisfying all
passive-admittance, bus-voltage (`[9 / 10, 11 / 10]`), branch phase-difference (`[-π / 6, π / 6]`),
and fixed-boundary-bus (`vTilde 1 = v 1 ∧ θTilde 1 = θ 1`) assumptions with nontrivial interior
voltage and angle perturbations at bus `0` (`vTilde 0 < v 0` and `θTilde 0 ≠ θ 0`), such that on
**both** the bus-`0` PMU voltage-magnitude channel `fun x ↦ x.1 0` **and** the receiving-end
nonlinear AC branch active-flow channel `fun x ↦ twoBusPassiveGrid.branchActiveTo x.1 x.2 0`:
1. the noiseless pre-attack measurement `z = h (v, θ)` satisfies `PassesBDD τ z h (v, θ)`,
2. `stealthAttackVector h (v, θ) (vTilde, θTilde)` (as well as the full multi-channel
   `acAttackVector` on `ACMeasurementSpace (Fin 2) (Fin 1)`) preserves `PassesBDD`, and
3. `attackVectorNorm h (v, θ) (vTilde, θTilde)` triggers `IsBadDataDetected` (`¬ PassesBDD`). -/
theorem erratum1_literal_eq1_acGrid_counterexample :
    ∃ (v θ vTilde θTilde : Fin 2 → ℝ) (τ : ℝ),
      0 < τ ∧
      (∀ e : Fin 1, 0 ≤ twoBusPassiveGrid.g e) ∧
      (∀ e : Fin 1, twoBusPassiveGrid.b e < 0) ∧
      (∀ i : Fin 2, 0 ≤ twoBusPassiveGrid.gShunt i) ∧
      (∀ i : Fin 2, 9 / 10 ≤ v i ∧ v i ≤ 11 / 10) ∧
      (∀ i : Fin 2, 9 / 10 ≤ vTilde i ∧ vTilde i ≤ 11 / 10) ∧
      |θ 0 - θ 1| ≤ Real.pi / 6 ∧
      |θTilde 0 - θTilde 1| ≤ Real.pi / 6 ∧
      (vTilde 1 = v 1 ∧ θTilde 1 = θ 1) ∧
      vTilde 0 < v 0 ∧
      θTilde 0 ≠ θ 0 ∧
      (let hVolt : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun x ↦ x.1 0
       PassesBDD τ (hVolt (v, θ)) hVolt (v, θ) ∧
         PassesBDD τ
           (attackedMeasurement (hVolt (v, θ)) (stealthAttackVector hVolt (v, θ) (vTilde, θTilde)))
           hVolt (vTilde, θTilde) ∧
         IsBadDataDetected τ
           (attackedMeasurement (hVolt (v, θ)) (attackVectorNorm hVolt (v, θ) (vTilde, θTilde)))
           hVolt (vTilde, θTilde) ∧
         ¬ PassesBDD τ
           (attackedMeasurement (hVolt (v, θ)) (attackVectorNorm hVolt (v, θ) (vTilde, θTilde)))
           hVolt (vTilde, θTilde)) ∧
      (let hFlow : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
         fun x ↦ twoBusPassiveGrid.branchActiveTo x.1 x.2 0
       PassesBDD τ (hFlow (v, θ)) hFlow (v, θ) ∧
         PassesBDD τ
           (attackedMeasurement (hFlow (v, θ)) (stealthAttackVector hFlow (v, θ) (vTilde, θTilde)))
           hFlow (vTilde, θTilde) ∧
         IsBadDataDetected τ
           (attackedMeasurement (hFlow (v, θ)) (attackVectorNorm hFlow (v, θ) (vTilde, θTilde)))
           hFlow (vTilde, θTilde) ∧
         ¬ PassesBDD τ
           (attackedMeasurement (hFlow (v, θ)) (attackVectorNorm hFlow (v, θ) (vTilde, θTilde)))
           hFlow (vTilde, θTilde)) ∧
      (let zAC : ACMeasurementSpace (Fin 2) (Fin 1) := acMeasurementMap twoBusPassiveGrid (v, θ)
       let aAC : ACMeasurementSpace (Fin 2) (Fin 1) :=
         acAttackVector twoBusPassiveGrid v θ vTilde θTilde
           (twoBusPassiveGrid.nodalActiveInj v θ)
           (twoBusPassiveGrid.nodalReactiveInj v θ)
           (twoBusPassiveGrid.nodalActiveInj vTilde θTilde)
           (twoBusPassiveGrid.nodalReactiveInj vTilde θTilde)
       PassesBDD τ (attackedMeasurement zAC aAC) (acMeasurementMap twoBusPassiveGrid)
         (vTilde, θTilde)) := by
  have hsrc : twoBusPassiveGrid.src = fun _ ↦ 0 := rfl
  have hdst : twoBusPassiveGrid.dst = fun _ ↦ 1 := rfl
  have hg : twoBusPassiveGrid.g = fun _ ↦ 1 := rfl
  have hb : twoBusPassiveGrid.b = fun _ ↦ -4 := rfl
  have hgSh : twoBusPassiveGrid.gShunt = fun _ ↦ 0 := rfl
  let v : Fin 2 → ℝ := ![21 / 20, 1]
  let θ : Fin 2 → ℝ := ![0, 0]
  let vTilde : Fin 2 → ℝ := ![19 / 20, 1]
  let θTilde : Fin 2 → ℝ := ![Real.pi / 6, 0]
  let τ : ℝ := 1 / 20
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨v, θ, vTilde, θTilde, τ, by norm_num [τ], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro e; rw [hg]; norm_num
  · intro e; rw [hb]; norm_num
  · intro i; rw [hgSh]
  · refine Fin.forall_fin_two.mpr ?_
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · refine Fin.forall_fin_two.mpr ?_
    simp only [vTilde, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, abs_zero]; linarith
  · simp only [θTilde, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [abs_of_pos (by linarith)]
  · simp [v, vTilde, θ, θTilde]
  · simp only [v, vTilde, Matrix.cons_val_zero]; norm_num
  · simp only [θ, θTilde, Matrix.cons_val_zero]; linarith
  · dsimp only
    exact stealth_vs_attackVectorNorm_of_lt (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ x.1 0)
      (v, θ) (vTilde, θTilde) τ
      (by simp only [v, vTilde, Matrix.cons_val_zero]; norm_num) (by norm_num [τ])
      (by simp only [v, vTilde, τ, Matrix.cons_val_zero]; norm_num)
  · dsimp only
    have hFlowPre : twoBusPassiveGrid.branchActiveTo v θ 0 = -1 / 20 := by
      simp only [PiCircuitGrid.branchActiveTo_apply, hsrc, hdst, hg, hb, polarActiveFlow_def,
        v, θ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.cos_zero, Real.sin_zero]
      norm_num
    have hFlowPost : twoBusPassiveGrid.branchActiveTo vTilde θTilde 0 ≤ -9 / 10 := by
      have hcos : 0 ≤ Real.cos (Real.pi / 6) := by rw [Real.cos_pi_div_six]; positivity
      have hval : twoBusPassiveGrid.branchActiveTo vTilde θTilde 0 =
          -9 / 10 - (19 / 20) * Real.cos (Real.pi / 6) := by
        simp only [PiCircuitGrid.branchActiveTo_apply, hsrc, hdst, hg, hb, polarActiveFlow_swap,
          vTilde, θTilde, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.sin_pi_div_six]
        ring
      linarith
    exact stealth_vs_attackVectorNorm_of_lt
      (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ twoBusPassiveGrid.branchActiveTo x.1 x.2 0)
      (v, θ) (vTilde, θTilde) τ
      (by dsimp only; linarith) (by norm_num [τ])
      (by change 1 / 20 < 2 * (twoBusPassiveGrid.branchActiveTo v θ 0 -
            twoBusPassiveGrid.branchActiveTo vTilde θTilde 0); linarith)
  · dsimp only
    rw [passesBDD_acAttackVector_nodalInj_iff]
    exact passesBDD_self (by norm_num [τ]) (acMeasurementMap twoBusPassiveGrid) (v, θ)

end ACGridCounterexample

end Papers.arxiv_2409_18331
