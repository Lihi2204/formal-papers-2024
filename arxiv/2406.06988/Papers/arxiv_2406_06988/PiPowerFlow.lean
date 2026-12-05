module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Iranpour, Mohammad Rasoul
   Narimani, "AC False Data Injection Attacks in Power Systems: Design and Optimization",
   arXiv:2406.06988v2, https://arxiv.org/abs/2406.06988v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Pi-Circuit AC Power Flow and Residual Primitives

Self-contained definitions and lemmas for polar voltage phasors, two-port $\Pi$-circuit branch
currents, active/reactive power flows, branch loss identities, branch admittance matrices
$Y_f, Y_t$, nodal power injections, and bad-data-detection residual thresholds supporting the
formalization of Iranpour and Narimani (`arXiv:2406.06988v2`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2406_06988.PiPowerFlow

section Residuals

/-- Exact additive-group characterization of measurement residual invariance under additive
false data injection `a`. -/
theorem residual_under_attack_sub_eq {E : Type*} [AddCommGroup E] (z a y' y : E) :
    (z + a) - y' = z - y ↔ a = y' - y := by
  constructor
  · intro h
    calc
      a = ((z + a) - y') - z + y' := by abel
      _ = (z - y) - z + y' := by rw [h]
      _ = y' - y := by abel
  · intro h
    rw [h]
    abel

/-- Under `a = y' - y`, both the residual vector and its norm are preserved identically. -/
theorem residual_under_attack_eq {E : Type*} [SeminormedAddCommGroup E] (z : E)
    {a y' y : E} (ha : a = y' - y) :
    (z + a) - y' = z - y ∧ ‖(z + a) - y'‖ = ‖z - y‖ := by
  have h : (z + a) - y' = z - y := (residual_under_attack_sub_eq z a y' y).mpr ha
  exact ⟨h, congrArg norm h⟩

/-- Residual threshold predicate `‖z - h x‖ ≤ τ` for residue-based bad data detection. -/
def IsResidualWithin {X E : Type*} [SeminormedAddCommGroup E] (h : X → E)
    (z : E) (x : X) (τ : ℝ) : Prop :=
  ‖z - h x‖ ≤ τ

theorem isResidualWithin_iff {X E : Type*} [SeminormedAddCommGroup E] (h : X → E)
    (z : E) (x : X) (τ : ℝ) :
    IsResidualWithin h z x τ ↔ ‖z - h x‖ ≤ τ := .rfl

/-- Threshold invariance of `IsResidualWithin` under a state-consistent attack `a = h x' - h x`. -/
theorem isResidualWithin_attack_iff {X E : Type*} [SeminormedAddCommGroup E] (h : X → E)
    (z : E) {a : E} {x x' : X} (ha : a = h x' - h x) (τ : ℝ) :
    IsResidualWithin h (z + a) x' τ ↔ IsResidualWithin h z x τ := by
  rw [isResidualWithin_iff, isResidualWithin_iff, (residual_under_attack_eq z ha).2]

end Residuals

section PiCircuit

/-- Polar complex voltage phasor `v * (cos θ + i sin θ)`. -/
noncomputable def polarPhasor (v θ : ℝ) : ℂ :=
  ⟨v * Real.cos θ, v * Real.sin θ⟩

@[simp]
theorem polarPhasor_re (v θ : ℝ) : (polarPhasor v θ).re = v * Real.cos θ := rfl

@[simp]
theorem polarPhasor_im (v θ : ℝ) : (polarPhasor v θ).im = v * Real.sin θ := rfl

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]
  ring

/-- Squared Euclidean distance between two polar voltage phasors. -/
theorem norm_polarPhasor_sub_sq (vi vj θi θj : ℝ) :
    ‖polarPhasor vi θi - polarPhasor vj θj‖ ^ 2 =
      vi ^ 2 + vj ^ 2 - 2 * vi * vj * Real.cos (θi - θj) := by
  rw [complex_norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, polarPhasor_re, polarPhasor_im]
  calc
    (vi * Real.cos θi - vj * Real.cos θj) ^ 2 + (vi * Real.sin θi - vj * Real.sin θj) ^ 2
      = vi ^ 2 * (Real.sin θi ^ 2 + Real.cos θi ^ 2) +
          vj ^ 2 * (Real.sin θj ^ 2 + Real.cos θj ^ 2) -
          2 * vi * vj * (Real.cos θi * Real.cos θj + Real.sin θi * Real.sin θj) := by ring
    _ = vi ^ 2 * 1 + vj ^ 2 * 1 - 2 * vi * vj * Real.cos (θi - θj) := by
        rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, Real.cos_sub]
    _ = vi ^ 2 + vj ^ 2 - 2 * vi * vj * Real.cos (θi - θj) := by ring

/-- Sending-end complex current of a $\Pi$-circuit branch with series admittance `g + i b` and
total shunt charging susceptance `i bc`. -/
noncomputable def piFromCurrent (g b bc : ℝ) (vi vj : ℂ) : ℂ :=
  (⟨g, b + bc / 2⟩ : ℂ) * vi - (⟨g, b⟩ : ℂ) * vj

/-- Receiving-end complex current of a $\Pi$-circuit branch with series admittance `g + i b` and
total shunt charging susceptance `i bc`. -/
noncomputable def piToCurrent (g b bc : ℝ) (vi vj : ℂ) : ℂ :=
  -(⟨g, b⟩ : ℂ) * vi + (⟨g, b + bc / 2⟩ : ℂ) * vj

/-- Sending-end active power flow on a $\Pi$-circuit branch. -/
noncomputable def piFromActive (g b vi vj θi θj : ℝ) : ℝ :=
  g * vi ^ 2 - g * vi * vj * Real.cos (θi - θj) - b * vi * vj * Real.sin (θi - θj)

theorem piFromActive_def (g b vi vj θi θj : ℝ) :
    piFromActive g b vi vj θi θj =
      g * vi ^ 2 - g * vi * vj * Real.cos (θi - θj) - b * vi * vj * Real.sin (θi - θj) := rfl

/-- Receiving-end active power flow on a $\Pi$-circuit branch. -/
noncomputable def piToActive (g b vi vj θi θj : ℝ) : ℝ :=
  g * vj ^ 2 - g * vi * vj * Real.cos (θi - θj) + b * vi * vj * Real.sin (θi - θj)

theorem piToActive_def (g b vi vj θi θj : ℝ) :
    piToActive g b vi vj θi θj =
      g * vj ^ 2 - g * vi * vj * Real.cos (θi - θj) + b * vi * vj * Real.sin (θi - θj) := rfl

/-- Sending-end reactive power flow on a $\Pi$-circuit branch. -/
noncomputable def piFromReactive (g b bc vi vj θi θj : ℝ) : ℝ :=
  -(b + bc / 2) * vi ^ 2 + b * vi * vj * Real.cos (θi - θj) - g * vi * vj * Real.sin (θi - θj)

theorem piFromReactive_def (g b bc vi vj θi θj : ℝ) :
    piFromReactive g b bc vi vj θi θj =
      -(b + bc / 2) * vi ^ 2 + b * vi * vj * Real.cos (θi - θj) -
        g * vi * vj * Real.sin (θi - θj) := rfl

/-- Receiving-end reactive power flow on a $\Pi$-circuit branch. -/
noncomputable def piToReactive (g b bc vi vj θi θj : ℝ) : ℝ :=
  -(b + bc / 2) * vj ^ 2 + b * vi * vj * Real.cos (θi - θj) + g * vi * vj * Real.sin (θi - θj)

theorem piToReactive_def (g b bc vi vj θi θj : ℝ) :
    piToReactive g b bc vi vj θi θj =
      -(b + bc / 2) * vj ^ 2 + b * vi * vj * Real.cos (θi - θj) +
        g * vi * vj * Real.sin (θi - θj) := rfl

/-- Total branch active loss `P_{ij} + P_{ji} = g * ‖V_i - V_j‖²`. -/
theorem piFromActive_add_piToActive_eq_normSq (g b vi vj θi θj : ℝ) :
    piFromActive g b vi vj θi θj + piToActive g b vi vj θi θj =
      g * ‖polarPhasor vi θi - polarPhasor vj θj‖ ^ 2 := by
  rw [piFromActive_def, piToActive_def, norm_polarPhasor_sub_sq]
  ring

/-- Strictly positive series conductance and distinct terminal phasors yield strictly positive
branch active loss. -/
theorem piFromActive_add_piToActive_pos {g vi vj θi θj : ℝ} (hg : 0 < g)
    (hne : polarPhasor vi θi ≠ polarPhasor vj θj) (b : ℝ) :
    0 < piFromActive g b vi vj θi θj + piToActive g b vi vj θi θj := by
  rw [piFromActive_add_piToActive_eq_normSq]
  exact mul_pos hg (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))

/-- Total branch reactive power consumption `Q_{ij} + Q_{ji}`. -/
theorem piFromReactive_add_piToReactive_eq_normSq (g b bc vi vj θi θj : ℝ) :
    piFromReactive g b bc vi vj θi θj + piToReactive g b bc vi vj θi θj =
      -b * ‖polarPhasor vi θi - polarPhasor vj θj‖ ^ 2 - (bc / 2) * (vi ^ 2 + vj ^ 2) := by
  rw [piFromReactive_def, piToReactive_def, norm_polarPhasor_sub_sq]
  ring

end PiCircuit

section AdmittanceMatrices

open Matrix

/-- Sending-end branch admittance matrix `Y_f`. -/
noncomputable def branchAdmittanceFromMatrix {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) : Matrix E V ℂ :=
  fun e j ↦
    (if j = fromNode e then (⟨g e, b e + bc e / 2⟩ : ℂ) else 0) +
      (if j = toNode e then -(⟨g e, b e⟩ : ℂ) else 0)

/-- Receiving-end branch admittance matrix `Y_t`. -/
noncomputable def branchAdmittanceToMatrix {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) : Matrix E V ℂ :=
  fun e j ↦
    (if j = fromNode e then -(⟨g e, b e⟩ : ℂ) else 0) +
      (if j = toNode e then (⟨g e, b e + bc e / 2⟩ : ℂ) else 0)

/-- Row-wise action of `branchAdmittanceFromMatrix` equals `piFromCurrent`. -/
theorem branchAdmittanceFromMatrix_mulVec_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v : V → ℂ) (e : E) :
    (branchAdmittanceFromMatrix fromNode toNode g b bc *ᵥ v) e =
      piFromCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) := by
  simp only [Matrix.mulVec, dotProduct, branchAdmittanceFromMatrix, piFromCurrent, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_mul, sub_eq_add_neg]

/-- Row-wise action of `branchAdmittanceToMatrix` equals `piToCurrent`. -/
theorem branchAdmittanceToMatrix_mulVec_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v : V → ℂ) (e : E) :
    (branchAdmittanceToMatrix fromNode toNode g b bc *ᵥ v) e =
      piToCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) := by
  simp only [Matrix.mulVec, dotProduct, branchAdmittanceToMatrix, piToCurrent, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end AdmittanceMatrices

section NodalInjections

/-- Net outgoing complex current at bus `m` including shunt admittance and incident
$\Pi$-branches. -/
noncomputable def nodalPiOutCurrent {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ) (v : V → ℂ) (m : V) : ℂ :=
  (⟨gsh m, bsh m⟩ : ℂ) * v m +
    (∑ e : E, if fromNode e = m then
      piFromCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) else 0) +
    (∑ e : E, if toNode e = m then
      piToCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) else 0)

theorem nodalPiOutCurrent_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ) (v : V → ℂ) (m : V) :
    nodalPiOutCurrent fromNode toNode gsh bsh g b bc v m =
      (⟨gsh m, bsh m⟩ : ℂ) * v m +
        (∑ e : E, if fromNode e = m then
          piFromCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) else 0) +
        (∑ e : E, if toNode e = m then
          piToCurrent (g e) (b e) (bc e) (v (fromNode e)) (v (toNode e)) else 0) := rfl

/-- Net outgoing active power injection at bus `m`. -/
noncomputable def nodalPiOutActive {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ) (v θ : V → ℝ) (m : V) : ℝ :=
  gsh m * (v m) ^ 2 +
    (∑ e : E, if fromNode e = m then
      piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
    (∑ e : E, if toNode e = m then
      piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem nodalPiOutActive_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ) (v θ : V → ℝ) (m : V) :
    nodalPiOutActive fromNode toNode gsh g b v θ m =
      gsh m * (v m) ^ 2 +
        (∑ e : E, if fromNode e = m then
          piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = m then
          piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

/-- Net outgoing reactive power injection at bus `m`. -/
noncomputable def nodalPiOutReactive {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ) (v θ : V → ℝ) (m : V) : ℝ :=
  -bsh m * (v m) ^ 2 +
    (∑ e : E, if fromNode e = m then
      piFromReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
    (∑ e : E, if toNode e = m then
      piToReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem nodalPiOutReactive_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ) (v θ : V → ℝ) (m : V) :
    nodalPiOutReactive fromNode toNode bsh g b bc v θ m =
      -bsh m * (v m) ^ 2 +
        (∑ e : E, if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
        (∑ e : E, if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

end NodalInjections

end Papers.arxiv_2406_06988.PiPowerFlow
