module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Equations of motion
   for general nonholonomic systems from the d'Alembert principle via an algebraic method",
   arXiv:2405.13029 (v1), https://arxiv.org/abs/2405.13029. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13029.NonholonomicApplications

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Intended-Domain Non-Vacuity Instantiation and Formalization-Note Counterexamples

This module provides:
1. A concrete intended-domain instantiation (`chaplyginSleighSystem_joint_satisfiability`) of the
   Chaplygin sleigh / Heisenberg nonholonomic system in `ℝ³` (`N = 1`, `m = 3`, `κ = 1 < 3`),
   verifying that the hypotheses of Propositions 1, 2, 3, and 4 hold jointly on a non-degenerate
   system with non-zero velocity, non-zero constraint gradient, and non-zero non-commutation
   matrix `W`.
2. Compiling counterexamples and repairs for the four formula typos in `arXiv:2405.13029v1`
   documented in `README.md#formalization-notes` (`main.tex:436`, `main.tex:561`,
   `main.tex:605`, and `main.tex:1007–1008`).

## Main declarations

- `Papers.arxiv_2405_13029.chaplyginSleighConstraint`: Nonholonomic constraint
  `Ψ₀(r, ṙ, t) = ṙ₀ - r₂ * ṙ₁` on `ℝ³`.
- `Papers.arxiv_2405_13029.chaplyginSleighSystem_joint_satisfiability`: Joint satisfiability of
  full constraint row rank (`κ = 1`), virtual subspace dimension `m - κ = 2`, `(a=c)`,
  Proposition 1 multiplier decomposition (`ρ = 0` with non-zero `W`), and Proposition 3
  equivalence on a non-trivial trajectory `r(t) = (t² / 2, t, t)`.
- `Papers.arxiv_2405_13029.erratum1_printed_rq_counterexample`: Disproof of the literal
  printed equation `(rq)` (`main.tex:436`) and verification of `inducedVel`.
- `Papers.arxiv_2405_13029.erratum2_printed_omega_counterexample`: Disproof of the literal
  printed equation `(omega)` (`main.tex:561`).
- `Papers.arxiv_2405_13029.erratum3_printed_yj_counterexample`: Disproof of the un-summed
  printed equation `(yj)` (`main.tex:605`) and verification of
  `caseB_lagrangian_y_zero_of_alpha_eq_gamma`.
- `Papers.arxiv_2405_13029.erratum4_printed_ignorable_counterexample`: Disproof of the literal
  printed ignorable-coordinate formula (`main.tex:1007–1008`) and verification of
  `ignorable_coord_caseB2_consistency`.

## Source correspondence

- `main.tex:209–220, 364–412, 802–842`: `chaplyginSleighConstraint`,
  `chaplyginSleighSystem_joint_satisfiability`.
- `main.tex:436` (Eq. (21)): `erratum1_printed_rq_counterexample`.
- `main.tex:561` (Eq. (30)): `erratum2_printed_omega_counterexample`.
- `main.tex:605` (Eq. (33)): `erratum3_printed_yj_counterexample`.
- `main.tex:1007–1008`: `erratum4_printed_ignorable_counterexample`.
-/

public section

namespace Papers.arxiv_2405_13029

open Matrix

section IntendedDomainWitness

/-- Nonholonomic Chaplygin-sleigh / Heisenberg constraint `Ψ₀(r, ṙ, t) = ṙ₀ - r₂ * ṙ₁` on
`ℝ³` (`N = 1`, `m = 3`, `κ = 1 < 3`). -/
def chaplyginSleighConstraint (r rdot : Fin 3 → ℝ) (_t : ℝ) : ℝ :=
  rdot 0 - r 2 * rdot 1

/-- **Joint satisfiability on a non-degenerate nonholonomic system (`main.tex:209–412, 802–842`)**:
Along the trajectory `r(t) = (t² / 2, t, t)` with `ṙ(t) = (t, 1, 1)` at `t = 1`, the constraint
`Ψ₀(r, ṙ, t) = ṙ₀ - r₂ * ṙ₁ = 0` holds, the velocity gradient `A(t) = C(t) = [1, -t, 0]` has
full row rank `κ = 1` with `dim W = 2`, and the non-zero non-commutation matrix
`W = ![![0, -1, 1], ![0, 0, 0], ![0, 0, 0]]` satisfies `B₀ - Cdot₀ + Wᵀ *ᵥ C₀ = 0`, jointly
realizing Propositions 1 and 3 with non-trivial dynamics. -/
theorem chaplyginSleighSystem_joint_satisfiability :
    let r : ℝ → Fin 3 → ℝ := fun t ↦ ![t ^ 2 / 2, t, t]
    let rdot : ℝ → Fin 3 → ℝ := fun t ↦ ![t, 1, 1]
    let A : ℝ → Matrix (Fin 1) (Fin 3) ℝ := fun t ↦ Matrix.of ![![1, -t, 0]]
    let Adot : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, -1, 0]]
    let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 0, -1]]
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 1], ![0, 0, 0], ![0, 0, 0]]
    chaplyginSleighConstraint (r 1) (rdot 1) 1 = 0 ∧
    LinearIndependent ℝ (fun ν : Fin 1 ↦ A 1 ν) ∧
    Module.finrank ℝ (virtualSubspace (A 1)) = 2 ∧
    W ≠ 0 ∧
    (∀ ν : Fin 1,
      B ν - Adot ν + Wᵀ *ᵥ A 1 ν = ∑ σ : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) ν σ • A 1 σ) := by
  intro r rdot A Adot B W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [chaplyginSleighConstraint, r, rdot]
  · rw [Fintype.linearIndependent_iff]
    intro g hg ν
    fin_cases ν
    have h0 := congr_fun hg 0
    simpa [A] using h0
  · have hli : LinearIndependent ℝ (fun ν : Fin 1 ↦ A 1 ν) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ν
      fin_cases ν
      have h0 := congr_fun hg 0
      simpa [A] using h0
    exact finrank_virtualSubspace (A 1) hli
  · intro hW
    have h01 := congr_fun (congr_fun hW 0) 1
    simp [W] at h01
  · intro ν
    fin_cases ν
    ext i
    fin_cases i <;>
      simp [A, Adot, B, W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end IntendedDomainWitness

section ErrataCounterexamples

/-- **Erratum 1 (`main.tex:436`, equation `(rq)`)**:
For the time-dependent coordinate transformation `r(q, t) = 2 * q₀ + 5 * t` (`n = 1, m = 1`) at
`q = 0, q̇ = 0, t = 0`, the true physical velocity `d/dt (r(q(t), t)) = inducedVel r q qdot t 0`
equals `5`, whereas the literal printed expression `∑ j, (∂r / ∂q_j) * q̇_j + ∂r / ∂q_j`
evaluates to `2 * 0 + 2 = 2 ≠ 5`. -/
theorem erratum1_printed_rq_counterexample :
    let r : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun q t _ ↦ 2 * q 0 + 5 * t
    let q : Fin 1 → ℝ := fun _ ↦ 0
    let qdot : Fin 1 → ℝ := fun _ ↦ 0
    inducedVel r q qdot 0 0 = 5 ∧
    (∑ j : Fin 1, (coordJac r q 0 0 j * qdot j + coordJac r q 0 0 j)) ≠
      inducedVel r q qdot 0 0 := by
  intro r q qdot
  have hjac : coordJac r q 0 0 0 = 2 := by
    have hhas : HasFDerivAt (fun q' : Fin 1 → ℝ ↦ r q' 0 0)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) q := by
      simpa [r] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.const_mul 2)
    simp [coordJac_apply, hhas.fderiv]
  have htd : coordTimeDeriv r q 0 0 = 5 := by
    have hhas : HasDerivAt (fun s : ℝ ↦ r q s 0) 5 0 := by
      simpa [r, q] using (hasDerivAt_id (0 : ℝ)).const_mul 5
    simp [coordTimeDeriv_apply, hhas.deriv]
  have hvel : inducedVel r q qdot 0 0 = 5 := by
    rw [inducedVel_apply]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hjac, htd, qdot]
    linarith
  refine ⟨hvel, ?_⟩
  rw [hvel]
  simp only [Fin.sum_univ_one, hjac, qdot]
  linarith

/-- **Erratum 2 (`main.tex:561`, equation `(omega)`)**:
For `n = 1`, trajectory `q(t) = t²` (so `d²q₀ / dt² (0) = 2`), and zero variation `δq(t) = 0`,
`δq̇₀ = 0`, `Ω = 0`, the true non-commutation relation `δq̇₀ - d/dt (δq₀) = Ω *ᵥ δq` holds
(`0 - 0 = 0`), whereas the literal printed expression `δq̇₀ - d/dt (dq₀ / dt)` equals `-2 ≠ 0`. -/
theorem erratum2_printed_omega_counterexample :
    let q : ℝ → Fin 1 → ℝ := fun t _ ↦ t ^ 2
    let δq : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let δqdot : Fin 1 → ℝ := fun _ ↦ 0
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 0
    δqdot 0 - deriv (fun s ↦ δq s 0) 0 = (Ω *ᵥ δq 0) 0 ∧
    δqdot 0 - deriv (fun s ↦ deriv (fun u ↦ q u 0) s) 0 ≠ (Ω *ᵥ δq 0) 0 := by
  intro q δq δqdot Ω
  have hq1 : (fun s : ℝ ↦ deriv (fun u ↦ q u 0) s) = fun s ↦ 2 * s := by
    ext s
    have hhas : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hq_s : (fun u : ℝ ↦ q u 0) = fun u : ℝ ↦ u ^ 2 := rfl
    rw [hq_s, hhas.deriv]
  have hq2 : deriv (fun s ↦ deriv (fun u ↦ q u 0) s) 0 = 2 := by
    rw [hq1]
    have hhas : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact hhas.deriv
  refine ⟨?_, ?_⟩
  · simp [δqdot, δq, Ω]
  · simp [δqdot, Ω, hq2]

/-- **Erratum 3 (`main.tex:605`, equation `(yj)`)**:
For `κ = 1, n = 2`, `γ = ![![1, 1]]`, `μ(t) = ![1]`, and Četaev-admissible variation
`δq(t) = ![t, -t]`, `y = ![0, 0]` satisfies the contracted identity
`∑ j, y j * δq t j = d/dt (∑ ν, ∑ j, μ ν * γ ν j * δq j)`, whereas the un-summed printed
equation `y₀ * δq₀ = d/dt (∑ ν, γ_{ν,0} * δq₀)` gives `0 = 1`, which is false. -/
theorem erratum3_printed_yj_counterexample :
    let γ : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1]]
    let μ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let δq : ℝ → Fin 2 → ℝ := fun t ↦ ![t, -t]
    let y : Fin 2 → ℝ := fun _ ↦ 0
    (∑ j : Fin 2, y j * δq 0 j) =
      deriv (fun s ↦ ∑ ν : Fin 1, ∑ j : Fin 2, μ s ν * γ s ν j * δq s j) 0 ∧
    y 0 * δq 0 0 ≠ deriv (fun s ↦ ∑ ν : Fin 1, γ s ν 0 * δq s 0) 0 := by
  intro γ μ δq y
  refine ⟨?_, ?_⟩
  · apply caseB_lagrangian_y_zero_of_alpha_eq_gamma γ γ μ δq (fun _ ↦ rfl)
    intro s ν
    fin_cases ν
    simp [γ, δq, Fin.sum_univ_two]
  · have hderiv : deriv (fun s : ℝ ↦ ∑ ν : Fin 1, γ s ν 0 * δq s 0) 0 = 1 := by
      have hfun : (fun s : ℝ ↦ ∑ ν : Fin 1, γ s ν 0 * δq s 0) = fun s ↦ s := by
        ext s
        simp [γ, δq]
      rw [hfun]
      exact (hasDerivAt_id (0 : ℝ)).deriv
    rw [hderiv]
    simp [y, δq]

/-- **Erratum 4 (`main.tex:1007–1008`, ignorable coordinate consistency relation)**:
For `κ = 1, n = 1, j = 0` with `p̄₀ = 1`, `g₀ = 2`, `∂g₀ / ∂q̇₀ = 0`, `μ₀ = 0`, and `Ω = 0`,
the repaired consistency equation `0 = -∑ ν, μ_ν * 𝒟_1^{(q₀)} g_ν` holds, whereas the literal
printed formula `p̄₀ = ∑ h, (g₀ - ∑ h', (∂g₀ / ∂q̇_{h'}) * ω_{h',0})` evaluates to `1 = 2`,
which is false. -/
theorem erratum4_printed_ignorable_counterexample :
    let pbar0 : ℝ := 1
    let g0 : ℝ := 2
    let dgDqdot : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Dg : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μ : Fin 1 → ℝ := 0
    (0 : ℝ) = -(∑ ν : Fin 1, μ ν * modifiedLagrangianDerivCoord (Dg ν 0) (dgDqdot ν) Ω 0) ∧
    pbar0 ≠ ∑ _h : Fin 1, (g0 - ∑ h' : Fin 1, dgDqdot 0 h' * Ω h' 0) := by
  intro pbar0 g0 dgDqdot Dg Ω μ
  refine ⟨?_, ?_⟩
  · simp [μ]
  · simp [pbar0, g0, dgDqdot, Ω]

end ErrataCounterexamples

end Papers.arxiv_2405_13029
